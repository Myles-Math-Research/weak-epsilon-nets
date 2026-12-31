import Weighted

namespace Nets
open Finset
open scoped Classical
noncomputable section

variable {q : ℕ}
abbrev Source := Pt (Coords 2)
def served (G : Finset (Label 2 q)) (X : Source) := G ∩ labels X
def units (G : Finset (Label 2 q)) (X : Source) : ℕ := if (served G X).card ≤ 1 then 1 else 3

/-- Pay at most the full deficit of one graph for a point on just that graph.
    Multiple labels on one source cost three units by the coordinate code. -/
theorem charge (G : Finset (Label 2 q)) (W : Finset (Box 2 q))
    (D : Label 2 q → Finset (Box 2 q)) (hd : ∀ h ∈ G, D h ⊆ W)
    (closed : Mixed G W) (M : Finset Source)
    (hit : ∀ h ∈ G, ∀ S ⊆ D h, 2*W.card ≤ 3*S.card → Hits M (hull (vertex h) S)) :
    3 * (∑ h ∈ G, (D h).card) ≤
      G.card * (2*W.card) + (∑ X ∈ M, units G X) * W.card := by
  let T := fun X => W ∩ common (labels X : Finset (Label 2 q))
  let code := fun X h => if h ∈ served G X then T X else ∅
  let price := fun X h => min W.card (3 * (code X h).card)
  have each (h) (hh : h ∈ G) :
      3 * (D h).card ≤ 2*W.card + ∑ X ∈ M, price X h := by
    by_cases big : ∃ X ∈ M, W.card ≤ price X h
    · obtain ⟨X,hX,hb⟩ := big
      have le := card_le_card (hd h hh)
      have eq := sum_erase_add M (fun Z => price Z h) hX
      omega
    push Not at big
    let U := M.biUnion (fun X => code X h)
    have sub : (D h).card ≤ (D h \ U).card + U.card := by
      have z := card_le_card (show D h ⊆ (D h \ U) ∪ U from by
        intro i hi; by_cases e : i ∈ U <;> simp [e,hi])
      exact z.trans (card_union_le _ _)
    have e : 3*(D h \ U).card < 2*W.card := by
      by_contra! he
      obtain ⟨X,hX,hx⟩ := hit h hh (D h \ U) sdiff_subset he
      obtain ⟨hl,x,hs,hc⟩ := replace_point h _ hx
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hs
      have hs' : h ∈ served G X := mem_inter.mpr ⟨hh,hl⟩
      apply hn
      refine mem_biUnion.mpr ⟨X,hX,?_⟩
      simp only [code,if_pos hs']
      exact mem_inter.mpr ⟨hd h hh hy,hc⟩
    have up : 3*U.card ≤ ∑ X ∈ M, price X h := by
      refine (Nat.mul_le_mul_left 3 card_biUnion_le).trans_eq ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro X hx
      have e' := big X hx
      unfold price at *
      omega
    omega
  have upper (X : Source) : ∑ h ∈ G, price X h ≤ units G X * W.card := by
    have bound : (served G X ×ˢ T X).card ≤ W.card := by
      apply local_code (served G X) (T X) W
      · intro x hx
        have e := (mem_filter.mp (mem_inter.mp hx).2).2
        exact mem_filter.mpr ⟨mem_univ _, fun h hh g hg =>
          e h (mem_inter.mp hh).2 g (mem_inter.mp hg).2⟩
      · exact fun a ha x hx => closed a (mem_inter.mp ha).1 x (mem_inter.mp hx).1
    have eq : ∑ h ∈ G, price X h =
        (served G X).card * min W.card (3 * (T X).card) := by
      have e : G.filter (· ∈ served G X) = served G X := by
        ext h; simp [served]
      calc
        _ = ∑ h ∈ G, if h ∈ served G X then min W.card (3 * (T X).card) else 0 := by
          apply sum_congr rfl
          intro h _
          by_cases he : h ∈ served G X <;> simp [price,code,he]
        _ = _ := by rw [← sum_filter,e,sum_const,smul_eq_mul]
    rw [eq]
    unfold units
    split
    · exact Nat.mul_le_mul (by assumption) (min_le_left _ _)
    · rw [card_product] at bound
      exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (by nlinarith)
  have up := sum_bound M _ _ (fun X _ => upper X)
  have lo := sum_bound G _ _ each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at lo
  rw [← sum_mul] at up
  exact lo.trans (Nat.add_le_add_left up _)

end
end Nets
