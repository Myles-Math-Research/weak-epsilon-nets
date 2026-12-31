import Lines
namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {q : ℕ}

theorem charged_transfer (G : Finset (Label 2 q)) (W : Finset (Box 2 q))
    (D : Label 2 q → Finset (Box 2 q)) (hd : ∀ h ∈ G, D h ⊆ W)
    (closed : Mixed G W) (P : Finset Source)
    (inside : ∀ h ∈ G, ∀ x ∈ D h, vertex h x ∈ P) (r : ℝ)
    (hr : 0 ≤ r) (cardP : 3*(P.card:ℝ) ≤ r*(2*W.card)) :
    ∃ A : Fin 6 → Coords 2 → ℕ, Set.InjOn (project A) ↑P ∧
      ∀ N, Weak (P.image (project A)) N r →
        3 * (∑ h ∈ G, (D h).card) ≤ G.card * (2*W.card) + (N.card*6)*W.card := by
  obtain ⟨A,ha,hf⟩ := available G P
  refine ⟨A,ha,fun N hn => ?_⟩
  let U := {i : Label 2 q × Finset (Box 2 q) //
     i.1 ∈ G ∧ i.2 ⊆ D i.1 ∧ 2*W.card ≤ 3*i.2.card}
  let C := fun i : U => hull (vertex i.val.1) i.val.2
  have hit (i : U) : ∃ X ∈ C i, project A X ∈ N := by
    obtain ⟨⟨h,S⟩,hh,hs,hc⟩ := i
    have heavy : (P.image (project A)).card ≤
        r * (((P.image (project A)).filter (· ∈ project A '' hull (vertex h) S)).card:ℝ) := by
      have le : S.card ≤
          ((P.image (project A)).filter (· ∈ project A '' hull (vertex h) S)).card := by
        apply card_le_card_of_injOn (fun x => project A (vertex h x))
        · intro x hx
          exact mem_filter.mpr ⟨mem_image_of_mem _ (inside h hh x (hs hx)),
            ⟨vertex h x,hull_mem hx,rfl⟩⟩
        · exact fun x hx y hy he =>
            vertex_inj h (ha (inside h hh x (hs hx)) (inside h hh y (hs hy)) he)
      rw [card_image_of_injOn ha]
      have hc' : 2*(W.card:ℝ) ≤ 3*S.card := by exact_mod_cast hc
      apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) hr)
      nlinarith [mul_le_mul_of_nonneg_left hc' hr]
    obtain ⟨_,hy,X,hX,rfl⟩ := hn _ (image_convex A _ (hull_convex _ _)) heavy
    exact ⟨X,hX,hy⟩
  choose x hx hN using hit
  let M := univ.image x
  have mhit (h) (hh : h ∈ G) (S) (hs : S ⊆ D h) (hc : 2*W.card ≤ 3*S.card) :
      Hits M (hull (vertex h) S) := by
    let i : U := ⟨(h,S),hh,hs,hc⟩
    exact ⟨x i,mem_image_of_mem _ (mem_univ _),hx i⟩
  have total : ∑ X ∈ M, units G X ≤ N.card * 6 := by
    have sub : ∀ X ∈ M, project A X ∈ N := by
      intro X hX
      obtain ⟨i,_,rfl⟩ := mem_image.mp hX
      exact hN i
    rw [← sum_fiberwise_of_maps_to sub]
    refine (sum_bound N _ (fun _ => 6) ?_).trans_eq (by simp)
    intro y _
    apply hf
    intro X hX
    obtain ⟨hM,hy⟩ := mem_filter.mp hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hM
    exact ⟨hy,i.val.1,i.property.1,i.val.2,hx i⟩
  exact (charge G W D hd closed M mhit).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ total) _)

/-- Improved constant. The incidence hypothesis is estimated separately in the paper. -/
theorem improved_six (G : Finset (Label 2 q)) (W : Finset (Box 2 q))
    (D : Label 2 q → Finset (Box 2 q)) (hd : ∀ h ∈ G, D h ⊆ W)
    (closed : Mixed G W) (P : Finset Source) (hp : P.Nonempty)
    (inside : ∀ h ∈ G, ∀ x ∈ D h, vertex h x ∈ P)
    (r L : ℝ) (hl : 0 ≤ L) (hr : 3*L ≤ 2*r) (hW : 0 < W.card)
    (cardG : (G.card:ℝ) = W.card*L) (cardP : (P.card:ℝ) ≤ W.card*L)
    (inc : (W.card:ℝ)^2 * (L - (5/54)*W.card) ≤ ((∑ h ∈ G, (D h).card : ℕ) : ℝ)) :
    Hard 6 r (3/20*L^2 - 5/108*((W.card:ℝ) - 9/5*L)^2) := by
  have hw : (0:ℝ) < W.card := by exact_mod_cast hW
  obtain ⟨A,_,hc⟩ := charged_transfer G W D hd closed P inside r (by linarith)
     (by nlinarith [mul_le_mul_of_nonneg_left hr hw.le])
  refine ⟨P.image (project A), hp.image _, fun N hn => ?_⟩
  have eq : 3 * ((∑ h ∈ G, (D h).card : ℕ) : ℝ) ≤
      (G.card:ℝ) * (2*W.card) + ((N.card:ℝ)*6)*W.card := by exact_mod_cast hc N hn
  rw [cardG] at eq
  apply le_of_mul_le_mul_right _ hw
  linarith

end
end Nets
