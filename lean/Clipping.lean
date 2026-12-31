import Main
namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {s q : ℕ}

def Mixed (G : Finset (Label s q)) (W : Finset (Box s q)) :=
  ∀ a ∈ G, ∀ x ∈ W, ∀ J : Finset (Fin s),
    (fun i => if i ∈ J then x i else a.1 i) ∈ W

/-- Keep only the part D h of each graph that is inside the point set.
    The budget for one original piercing point is still |W|. -/
theorem clipped_count (G : Finset (Label s q)) (W : Finset (Box s q))
    (D : Label s q → Finset (Box s q)) (hd : ∀ h ∈ G, D h ⊆ W)
    (closed : Mixed G W) (M : Finset (Pt (Coords s)))
    (hit : ∀ h ∈ G, ∀ S ⊆ D h, W.card ≤ 2*S.card → Hits M (hull (vertex h) S)) :
    2 * (∑ h ∈ G, (D h).card) ≤ G.card * W.card + 2*(M.card * W.card) := by
  let L := fun X => G ∩ (labels X : Finset (Label s q))
  let T := fun X => W ∩ common (labels X : Finset (Label s q))
  let U := M.biUnion (fun X => L X ×ˢ T X)
  have upper : U.card ≤ M.card * W.card := by
    have le (X) : (L X ×ˢ T X).card ≤ W.card := by
      apply local_code (L X) (T X) W
      · intro x hx
        have e := (mem_filter.mp (mem_inter.mp hx).2).2
        exact mem_filter.mpr ⟨mem_univ _, fun h hh g hg =>
          e h (mem_inter.mp hh).2 g (mem_inter.mp hg).2⟩
      · exact fun a ha x hx => closed a (mem_inter.mp ha).1 x (mem_inter.mp hx).1
    refine card_biUnion_le.trans ((sum_bound M _ (fun _ => W.card)
      (fun X _ => le X)).trans ?_)
    simp
  let R := fun h => univ.filter (fun x => (h,x) ∈ U)
  have each (h) (hh : h ∈ G) : 2 * (D h).card ≤ W.card + 2*(R h).card := by
    by_contra! he
    have he' : (D h).card ≤ (D h \ R h).card + (R h).card := by
      have z := card_le_card (show D h ⊆ (D h \ R h) ∪ R h from by
        intro i hi; by_cases e : i ∈ R h <;> simp [e,hi])
      exact z.trans (card_union_le _ _)
    obtain ⟨X,hm,hx⟩ := hit h hh (D h \ R h) sdiff_subset (by omega)
    obtain ⟨hl,x,hs,hc⟩ := replace_point h _ hx
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hs
    exact hn (mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨_,hm,
      mem_product.mpr ⟨mem_inter.mpr ⟨hh,hl⟩,mem_inter.mpr ⟨hd h hh hy,hc⟩⟩⟩⟩)
  have totals : (∑ h ∈ G, (R h).card) ≤ U.card := by
    have hz (h : Label s q) : (R h).card = ∑ x, if (h,x) ∈ U then 1 else (0:ℕ) := by
      simp [sum_boole,R]
    have eq : (∑ h, (R h).card) = U.card := by
      simp_rw [hz]
      rw [← Fintype.sum_prod_type (fun z : Label s q × Box s q => if z ∈ U then 1 else (0:ℕ))]
      simp
    have e := sum_sdiff (f:=fun h => (R h).card) (subset_univ G)
    omega
  have le := sum_bound G _ _ each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at le
  exact le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (totals.trans upper)) _)

/-- Finite quantitative form of the trimmed construction used for the
    six-dimensional constant. The input cardinality only needs an upper bound. -/
theorem clipped_bound (G : Finset (Label s q)) (W : Finset (Box s q))
    (D : Label s q → Finset (Box s q)) (hd : ∀ h ∈ G, D h ⊆ W)
    (closed : Mixed G W) (P : Finset (Pt (Coords s))) (hp : P.Nonempty)
    (inside : ∀ h ∈ G, ∀ x ∈ D h, vertex h x ∈ P)
    (r t : ℝ) (hr : 0 ≤ r) (hW : 0 < W.card) (cardP : 2*(P.card:ℝ) ≤ r*W.card)
    (inc : ((G.card:ℝ) + 2*dim s*t) * W.card ≤ 2 * ((∑ h ∈ G, (D h).card : ℕ) : ℝ)) :
    Hard (dim s) r t := by
  refine lower_transfer _ (dim_pos s) r _ hr P hp
    (fun h : Label s q => chartP (offset h)) (fun h => chartV (offset h) (direction h))
    (vars_card s) vertex vertex_chart
    (fun h S => h ∈ G ∧ S ⊆ D h ∧ W.card ≤ 2*S.card)
    (fun h _ hs x hx => inside h hs.1 x (hs.2.1 hx)) vertex_inj ?_ ?_
  · rintro h S ⟨_,_,hs⟩
    have e : (W.card:ℝ) ≤ 2*S.card := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_left e hr]
  · intro M hm
    have e := clipped_count G W D hd closed M (fun h hh S hs hc => hm h S ⟨hh,hs,hc⟩)
    have er : 2*((∑ h ∈ G, (D h).card : ℕ) : ℝ) ≤
        (G.card:ℝ) * W.card + 2*((M.card:ℝ)*W.card) := by exact_mod_cast e
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < W.card by exact_mod_cast hW)
    linarith

end
end Nets
