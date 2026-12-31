import Rank

namespace Nets
open Finset
noncomputable section
variable {R X : Type}
def Relation (s : Finset R) (a : R → X → ℝ) (c : R → ℝ) :=
  ∀ x, ∑ i ∈ s, c i * a i x = 0

theorem circuit [Fintype R] (a : R → X → ℝ) (h : ¬ Free univ a) :
    ∃ (s : Finset R) (c : R → ℝ), s.Nonempty ∧ Relation s a c ∧
     (∀ i ∈ s, c i ≠ 0) ∧ ∀ t : Finset R, t ⊂ s → Free t a := by
  classical
  let U := univ.powerset.filter (fun s => ¬ Free s a)
  obtain ⟨s,hs,hm⟩ := U.exists_min_image card ⟨univ, by simp [U,h]⟩
  have hmin : ∀ t : Finset R, t ⊂ s → Free t a := by
    intro t ht
    by_contra hh
    exact (not_lt.mpr (hm t (by simp [U,hh]))) (card_lt_card ht)
  have nf := (mem_filter.mp hs).2
  unfold Free at nf
  push Not at nf
  obtain ⟨c, hc, j, hj, hn⟩ := nf
  refine ⟨s, c, ⟨j,hj⟩, hc, ?_, hmin⟩
  intro i hi e
  have hh := hmin (s.erase i) (erase_ssubset hi)
  apply hn
  apply hh c _ j (mem_erase.mpr ⟨fun he => hn (he.symm ▸ e), hj⟩)
  intro x
  have eq := sum_erase_add s (fun k => c k * a k x) hi
  simpa [hc x, e] using eq

theorem rel_unique [DecidableEq R] {s : Finset R} {a : R → X → ℝ}
    {j} (hj : j ∈ s) (hf : Free (s.erase j) a) {b : R → ℝ}
    (hb : Relation s a b) (hz : b j = 0) :
    ∀ i ∈ s, b i = 0 := by
  intro i hi
  by_cases he : i = j
  · exact he.symm ▸ hz
  apply hf b _ i (mem_erase.mpr ⟨he, hi⟩)
  intro x
  have eq := sum_erase_add s (fun k => b k * a k x) hj
  simpa [hb x, hz] using eq

/-- A minimal row dependency at a persistent rank maximum must annihilate
    the first variation at every common zero. -/
theorem tangent {s : Finset R} {a g : R → X → ℝ} {c : R → ℝ}
    {j} (hj : j ∈ s) (hn : c j ≠ 0) (hf : ∀ t : Finset R, t ⊂ s → Free t a)
    (hc : Relation s a c)
    (hm : ∀ n : ℕ, ¬ Free s (fun i x => a i x + (n:ℝ) * g i x))
    {x : X} (hx : ∀ i, a i x = 0) :
    ∑ i ∈ s, c i * g i x = 0 := by
  classical
  by_contra he
  let u (z : X) := ∑ i ∈ s, c i * g i z
  let b (n : ℕ) (i : R) (z : X) :=
    if i = j then u z else a i z + (n:ℝ) * g i z
  have poly : ∀ i z, Pol (fun n => b n i z) := by
    intro i z
    by_cases h : i = j
    · simp only [b,if_pos h]; exact ⟨_, deg_const 0 _⟩
    · simp only [b,if_neg h]; exact pol_line _ _
  have fr : Free s (b 0) := by
    intro d hd i hi
    have hdj : d j = 0 := by
      have hdx := hd x
      rw [sum_eq_single j] at hdx
      · exact (mul_eq_zero.mp (show d j * u x = 0 by simpa [b] using hdx)).resolve_right he
      · intro k _ hkj; simp [b,hkj,hx]
      · simp [hj]
    have ha : Relation s a d := by
      intro z
      refine (sum_congr rfl ?_).trans (hd z)
      intro k _
      by_cases hh : k = j
      · simp [hh, hdj]
      · simp [b, hh]
    exact rel_unique hj (hf _ (erase_ssubset hj)) ha hdj i hi
  obtain ⟨n,hl⟩ := persist s b poly fr
  let t := n + 1
  have ht : (t:ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  apply hm t
  let f (i : R) (z : X) := a i z + (t:ℝ) * g i z
  intro d hd
  change Relation s f d at hd
  let e (i : R) := if i = j then d j * (t:ℝ) else c j * d i - d j * c i
  have cf : ∀ z, ∑ i ∈ s, c i * f i z = (t:ℝ) * u z := by
    intro z
    simp only [f, mul_add, sum_add_distrib, hc z, zero_add, u]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have eb : Relation s (b t) e := by
    intro z
    calc
      _ = (∑ i ∈ s, (c j * d i - d j * c i) * f i z) + d j * ((t:ℝ) * u z) := by
        rw [← sum_erase_add _ _ hj, ← sum_erase_add s (fun i => (c j*d i-d j*c i)*f i z) hj]
        have eq : (∑ i ∈ s.erase j, e i * b t i z) =
            ∑ i ∈ s.erase j, (c j*d i-d j*c i)*f i z := by
          apply sum_congr rfl
          intro i hi
          simp [e,b,f,(mem_erase.mp hi).1]
        rw [eq]
        simp only [e,b,if_true]
        ring
      _ = c j * (∑ i ∈ s, d i * f i z) - d j * (∑ i ∈ s, c i * f i z) + d j * ((t:ℝ)*u z) := by
        congr 1
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hd z, cf]; ring
  have ez := hl t (by unfold t; omega) e eb
  have dz : d j = 0 := (mul_eq_zero.mp (by simpa [e] using ez j hj : d j * (t:ℝ) = 0)).resolve_right ht
  intro i hi
  by_cases h : i = j
  · exact h.symm ▸ dz
  · simpa [e,h,dz,hn] using ez i hi

end
end Nets
