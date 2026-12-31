import Improved

namespace Nets
open Finset
noncomputable section

/-- Conversion of centred to nonnegative coordinates, with two slopes. -/
theorem shear (x z a b k y c : ℝ) (eq : y = c + a*x + b*z) :
    y + k*((x+k)+(z+k)) + 2*k^2 =
      (c + 4*k^2 - k*((a+k)+(b+k))) + (a+k)*(x+k) + (b+k)*(z+k) := by
  rw [eq]
  ring

theorem odd_round (v : ℝ) (hv : 0 ≤ v) :
    ∃ k : ℕ, (2*(k:ℝ))^2 ≤ v ∧ v < (2*(k:ℝ)+2)^2 := by
  have hex : ∃ n : ℕ, v < (2*(n:ℝ))^2 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (v+1)
    exact ⟨n,by nlinarith⟩
  have ht := Nat.find_spec hex
  have hp : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at ht
    norm_num at ht
    linarith
  let k := Nat.find hex - 1
  have e : Nat.find hex = k + 1 := by unfold k; omega
  refine ⟨k,le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega)),?_⟩
  rw [e,Nat.cast_add,Nat.cast_one] at ht
  convert ht using 1
  ring

theorem finite_round (r : ℝ) (hr : 2 ≤ r) :
    ∃ L k : ℕ, 0 < L ∧ 3*(L:ℝ) ≤ 2*r ∧
      r^2/15 - r ≤ 3/20*(L:ℝ)^2 - 5/108*((2*(k:ℝ)+1)^2 - 9/5*L)^2 := by
  have hex : ∃ n : ℕ, 2*r < 3*(n:ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact ⟨n,by linarith⟩
  have ht := Nat.find_spec hex
  have hp : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at ht
    norm_num at ht
    linarith
  let L := Nat.find hex - 1
  have e : Nat.find hex = L+1 := by unfold L; omega
  have le := le_of_not_gt (Nat.find_min hex (show L < Nat.find hex by omega))
  rw [e,Nat.cast_add,Nat.cast_one] at ht
  have hl : (0:ℝ) < L := by linarith
  let v := 9/5*(L:ℝ)
  obtain ⟨k,hk,hk'⟩ := odd_round v (by unfold v; positivity)
  refine ⟨L,k,by exact_mod_cast hl,le,?_⟩
  have hq : (2*(k:ℝ)+1)^2 ≤ 2*v+2 := by nlinarith [sq_nonneg (2*(k:ℝ)-1)]
  have hq' : ((2*(k:ℝ)+1)^2 - v)^2 ≤ 10*v+7 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'.le)]
  unfold v at hq'
  nlinarith [sq_nonneg (2*r-3*(L:ℝ)),mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 2*r by linarith)]

end
end Nets
