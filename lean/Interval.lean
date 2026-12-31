import Finish
namespace Nets
open Finset
open scoped Classical
noncomputable section

theorem interval (L u v : ℕ) :
    (L:ℝ) ≤ (∑ c : Fin L, if u ≤ v+c.val ∧ v+c.val < u+L then (1:ℝ) else 0) +
    |(v:ℝ)-u| := by
  let S := univ.filter (fun c : Fin L => u ≤ v+c.val ∧ v+c.val < u+L)
  rw [sum_boole]
  change (L:ℝ) ≤ (S.card:ℝ) + _
  rcases le_total u v with e|e
  · let f (x : Fin (L-(v-u))) : Fin L := ⟨x.val,by omega⟩
    have h : (univ : Finset (Fin (L-(v-u)))).card ≤ S.card := by
      apply card_le_card_of_injOn f
      · intro x _
        exact mem_filter.mpr ⟨mem_univ _,by unfold f; dsimp; omega⟩
      · exact fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin L => x.val) h)
    simp at h
    have le : L ≤ S.card + (v-u) := by omega
    have h' : (L:ℝ) ≤ S.card + ((v-u:ℕ):ℝ) := by exact_mod_cast le
    rw [Nat.cast_sub e] at h'
    rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ (v:ℤ)-u by omega))]
    exact h'
  · let f (x : Fin (L-(u-v))) : Fin L := ⟨x.val+(u-v),by omega⟩
    have h : (univ : Finset (Fin (L-(u-v)))).card ≤ S.card := by
      apply card_le_card_of_injOn f
      · intro x _
        exact mem_filter.mpr ⟨mem_univ _,by unfold f; dsimp; omega⟩
      · intro x _ y _ h
        exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
    simp at h
    have le : L ≤ S.card + (u-v) := by omega
    have h' : (L:ℝ) ≤ S.card + ((u-v:ℕ):ℝ) := by exact_mod_cast le
    rw [Nat.cast_sub e] at h'
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast e))]
    exact h'

abbrev Digit (k : ℕ) := Fin (2*k+1)
abbrev Pair (k : ℕ) := Digit k × Digit k
def centre {k : ℕ} (x : Digit k) : ℝ := (x.val:ℝ)-k

theorem sym_finite (k : ℕ) (f : ℝ → ℝ) : symSum k f = ∑ x : Digit k, f (centre x) := by
  have aux (n : ℕ) : symSum n f = ∑ i ∈ range (2*n+1), f ((i:ℝ)-n) := by
    induction n with
    | zero => simp [symSum]
    | succ n ih =>
      rw [symSum,ih,show 2*(n+1)+1 = (2*n+1+1)+1 by omega,
        sum_range_succ _ (2*n+1+1),sum_range_succ' _ (2*n+1)]
      have e (i : ℕ) : ((i+1:ℕ):ℝ)-((n+1:ℕ):ℝ) = (i:ℝ)-n := by push_cast; ring
      simp only [e]
      push_cast
      rw [show 2*(n:ℝ)+1-(n:ℝ) = (n:ℝ)+1 by ring]
      simp only [zero_sub]
      ring
  exact (aux k).trans (Fin.sum_univ_eq_sum_range (fun i => f ((i:ℝ)-k)) _).symm

def centred_dot {k : ℕ} (a x : Pair k) := centre a.1 * centre x.1 + centre a.2 * centre x.2

theorem total_finite (k : ℕ) :
    total_loss k k = ∑ a : Pair k, ∑ x : Pair k, |centred_dot a x| := by
  simp only [total_loss,boundary,block,sym_finite,Pair,Fintype.sum_prod_type,centred_dot]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

end
end Nets
