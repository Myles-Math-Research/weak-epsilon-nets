import Counting

namespace Nets
open Finset
noncomputable section
open scoped Classical

theorem dim_pos (s : ℕ) : 0 < dim s := by
  unfold dim
  have : 2 ≤ (s+1)*(s+2) := by nlinarith
  omega

theorem vertex_inj {s q : ℕ} (h : Label s q) : Function.Injective (vertex h) := by
  intro x y e
  funext i
  apply Fin.ext
  have he := congrFun e (none,some (some i))
  simpa [vertex,moment,grid] using he

/-- The finite witness lower bound, with arbitrary real piercing points. -/
theorem grid_bound (s q : ℕ) (hq : 0 < q) (r : ℝ)
    (hr : 2*((s:ℝ)+1)*q^2 ≤ r) :
    Hard (dim s) r ((q:ℝ)^(s+2) / (2*(dim s:ℝ))) := by
  let points : Inputs s q → Pt (Coords s) := fun z => moment (grid z.1 z.2.val)
  let P := univ.image points
  have hin (h : Label s q) (x : Box s q) : vertex h x ∈ P :=
    mem_image.mpr ⟨(x,⟨ht h x,height_lt h x⟩),mem_univ _,rfl⟩
  let a : Box s q := fun _ => ⟨0,hq⟩
  have hn : P.Nonempty := ⟨_,hin (a,⟨0,pow_pos hq _⟩) a⟩
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  refine lower_transfer (dim s) (dim_pos s) r _ hr0 P hn
    (fun h : Label s q => chartP (offset h)) (fun h => chartV (offset h) (direction h))
    (vars_card s) vertex vertex_chart (fun _ S => q^s ≤ 2*S.card)
    (fun h _ _ x _ => hin h x) vertex_inj ?_ ?_
  · intro _ S hs
    have pc : P.card ≤ q^s * ((s+1)*q^2) := by
      apply card_image_le.trans
      simp [Inputs,Box]
    have hs' : (q:ℝ)^s ≤ 2*S.card := by exact_mod_cast hs
    calc
      (P.card:ℝ) ≤ (q:ℝ)^s * (((s:ℝ)+1)*q^2) := by exact_mod_cast pc
      _ ≤ (2*S.card) * (((s:ℝ)+1)*q^2) := mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = 2*((s:ℝ)+1)*q^2*S.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
  · intro M hm
    have hd : (0:ℝ) < dim s := by exact_mod_cast dim_pos s
    have he : (q:ℝ)^(s+2) ≤ 2*M.card := by exact_mod_cast tally M hm hq
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he hd.le]

theorem scale (a r : ℝ) (ha : 1 ≤ a) (hr : a ≤ r) :
    ∃ q : ℕ, 0 < q ∧ a*q^2 ≤ r ∧ r ≤ (4*a)*q^2 := by
  have hex : ∃ n : ℕ, r < a*(n:ℝ)^2 := by
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n, hn.trans_le ?_⟩
    have h : 1 ≤ (n:ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (n:ℝ))]
  have he := Nat.find_spec hex
  have hp : Nat.find hex ≠ 0 := by intro e; rw [e] at he; norm_num at he; linarith
  let q := Nat.find hex - 1
  have eq : Nat.find hex = q + 1 := by unfold q; omega
  have le := le_of_not_gt (Nat.find_min hex (show q < Nat.find hex by omega))
  rw [eq,Nat.cast_add,Nat.cast_one] at he
  have hq : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega] at he
    norm_num at he
    linarith
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨q,hq,le,he.le.trans ?_⟩
  have e : ((q:ℝ)+1)^2 ≤ 4*(q:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ a)]

theorem main_bound : Target := by
  intro s _
  let a := 2*((s:ℝ)+1)
  let b := 2*(dim s:ℝ)
  have hd : (0:ℝ) < dim s := by exact_mod_cast dim_pos s
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have ha' : 0 < a := by linarith
  have hb : 0 < b := by unfold b; positivity
  refine ⟨1 / ((4*a)^(s+2) * b^2),by positivity,a,ha,fun r hr => ?_⟩
  obtain ⟨q,hq,h1,h2⟩ := scale a r ha hr
  obtain ⟨P,hp,h⟩ := grid_bound s q hq r h1
  refine ⟨P,hp,fun N hn => ?_⟩
  have ht : (q:ℝ)^(s+2) ≤ (N.card:ℝ) * b := (div_le_iff₀ hb).mp (h N hn)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((4*a)*(q:ℝ)^2)^(s+2) := pow_le_pow_left₀ (by linarith) h2 _
    _ = (4*a)^(s+2) * ((q:ℝ)^(s+2))^2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
    _ ≤ (4*a)^(s+2) * ((N.card:ℝ)*b)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ht _) (by positivity)
    _ = _ := by ring

theorem six : Six := by
  refine ⟨1 / (12 * 24^2), by norm_num, 6, by norm_num, fun r hr => ?_⟩
  obtain ⟨q,hq,h1,h2⟩ := scale 6 r (by norm_num) hr
  obtain ⟨P,hp,h⟩ := grid_bound 2 q hq r (by norm_num; exact h1)
  refine ⟨P,hp,fun N hn => ?_⟩
  have ht := h N hn
  norm_num [dim] at ht
  have hr2 := pow_le_pow_left₀ (by linarith : 0 ≤ r) h2 2
  rw [mul_pow,← pow_mul] at hr2
  norm_num at hr2
  change (q:ℝ)^4 / 12 ≤ (N.card:ℝ) at ht
  linarith

end
end Nets
