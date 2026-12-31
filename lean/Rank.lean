import Questions
/- A finite, elementary polynomial argument. All perturbation parameters
   are natural numbers. We only need eventual nonvanishing. -/
namespace Nets
open Finset
noncomputable section

def Deg : ℕ → (ℕ → ℝ) → Prop
  | 0, f => ∀ t, f t = f 0
  | n+1, f => ∀ a : ℕ, ∃ g, Deg n g ∧ ∀ t : ℕ, f t = f a + ((t:ℝ) - a) * g t

def Pol (f : ℕ → ℝ) := ∃ n, Deg n f

theorem deg_const (n : ℕ) (c : ℝ) : Deg n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro a
    exact ⟨_, ih 0, by simp⟩

theorem deg_up {n : ℕ} {f} (h : Deg n f) : Deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro a
    refine ⟨_, deg_const 0 0, fun t => ?_⟩
    simpa using (h t).trans (h a).symm
  | succ n ih =>
    intro a
    obtain ⟨g, hg, e⟩ := h a
    exact ⟨g, ih hg, e⟩

theorem deg_le {n m : ℕ} {f} (h : Deg n f) (e : n ≤ m) : Deg m f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_up ih

theorem deg_sub {n : ℕ} {f g} (hf : Deg n f) (hg : Deg n g) :
    Deg n (fun t => f t - g t) := by
  induction n generalizing f g with
  | zero => exact fun t => congrArg₂ (· - ·) (hf t) (hg t)
  | succ n ih =>
    intro a
    obtain ⟨u, hu, eu⟩ := hf a
    obtain ⟨v, hv, ev⟩ := hg a
    refine ⟨_, ih hu hv, fun t => ?_⟩
    dsimp only
    rw [eu t, ev t]
    ring

theorem deg_scale {n : ℕ} {f} (hf : Deg n f) (c : ℝ) :
    Deg n (fun t => c * f t) := by
  induction n generalizing f with
  | zero => exact fun t => congrArg (c * ·) (hf t)
  | succ n ih =>
    intro a
    obtain ⟨u, hu, eu⟩ := hf a
    refine ⟨_, ih hu, fun t => ?_⟩
    dsimp only
    rw [eu t]
    ring

theorem deg_mul {n m : ℕ} {f g} (hf : Deg n f) (hg : Deg m g) :
    Deg (n+m) (fun t => f t * g t) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.zero_add]
    have e : f = fun _ => f 0 := funext hf
    rw [e]
    exact deg_scale hg _
  | succ n ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨u, hu, eu⟩ := hf a
    obtain ⟨v, hv, ev⟩ := deg_up hg a
    refine ⟨_, deg_sub (ih hu) (deg_le (deg_scale hv (-f a)) (Nat.le_add_left m n)), fun t => ?_⟩
    dsimp only
    rw [eu t, ev t]
    ring

theorem Pol.sub {f g} (hf : Pol f) (hg : Pol g) : Pol (fun t => f t - g t) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨max n m, deg_sub (deg_le hn (le_max_left _ _)) (deg_le hm (le_max_right _ _))⟩

theorem Pol.mul {f g} (hf : Pol f) (hg : Pol g) : Pol (fun t => f t * g t) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨_, deg_mul hn hm⟩

theorem pol_line (a b : ℝ) : Pol (fun t => a + (t:ℝ)*b) :=
  ⟨1, fun _ => ⟨_, deg_const 0 b, by intro t; ring⟩⟩

def Late (P : ℕ → Prop) := ∃ n : ℕ, ∀ t ≥ n, P t
theorem Pol.late {f} (h : Pol f) {b : ℕ} (hb : f b ≠ 0) : Late (fun t => f t ≠ 0) := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing f with
  | zero => exact ⟨0, fun t _ => fun ht => hb (((hn b).trans (hn t).symm).trans ht)⟩
  | succ n ih =>
    by_cases he : ∃ a, f a = 0
    · obtain ⟨a, ha⟩ := he
      obtain ⟨g, hg, e⟩ := hn a
      have hbg : g b ≠ 0 := by
        intro h0
        apply hb
        simpa [ha, h0] using e b
      obtain ⟨m,hm⟩ := ih hbg hg
      refine ⟨max m (a+1), fun t ht => ?_⟩
      have hat : (a:ℝ) < t := by exact_mod_cast (show a < t by omega)
      change f t ≠ 0
      rw [e t, ha, zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr hat.ne') (hm t (by omega))
    · exact ⟨0, fun t _ ht => he ⟨t, ht⟩⟩

variable {R X : Type}

def Free (s : Finset R) (a : R → X → ℝ) :=
  ∀ c : R → ℝ, (∀ x, ∑ i ∈ s, c i * a i x = 0) → ∀ i ∈ s, c i = 0

def elim (a : R → X → ℝ) (j : R) (x : X) (i : R) (z : X) :=
  a j x * a i z - a i x * a j z

theorem pivot {s : Finset R} [DecidableEq R] {a : R → X → ℝ} {j : R}
    (hj : j ∉ s) {x : X} (hx : a j x ≠ 0) :
    Free (insert j s) a ↔ Free s (elim a j x) := by
  constructor
  · intro h c hc
    let b (i : R) := if i = j then -(∑ k ∈ s, c k * a k x) else a j x * c i
    have e : ∀ z, ∑ i ∈ insert j s, b i * a i z = 0 := by
      intro z
      rw [sum_insert hj]
      have l : ∑ i ∈ s, b i * a i z = ∑ i ∈ s, a j x * (c i * a i z) := by
        apply sum_congr rfl
        intro i hi
        simp [b, ne_of_mem_of_not_mem hi hj, mul_assoc]
      rw [l, ← mul_sum]
      have ez := hc z
      simp only [elim, mul_sub, sum_sub_distrib] at ez
      have e1 : (∑ i ∈ s, c i * (a j x * a i z)) = a j x * ∑ i ∈ s, c i * a i z :=
        by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have e2 : (∑ i ∈ s, c i * (a i x * a j z)) = (∑ i ∈ s, c i * a i x) * a j z :=
        by rw [sum_mul]; simp only [mul_assoc]
      rw [e1,e2] at ez
      simp only [b, if_true]
      linarith
    intro i hi
    have hh := h b e i (mem_insert_of_mem hi)
    simp only [b, if_neg (ne_of_mem_of_not_mem hi hj)] at hh
    exact (mul_eq_zero.mp hh).resolve_left hx
  · intro h c hc
    have e : ∀ z, ∑ i ∈ s, c i * elim a j x i z = 0 := by
      intro z
      calc
        _ = a j x * (∑ i ∈ s, c i * a i z) - a j z * (∑ i ∈ s, c i * a i x) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by unfold elim; ring
        _ = 0 := by
          have h1 := hc z
          have h2 := hc x
          rw [sum_insert hj] at h1 h2
          rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2]
          ring
    have hs := h c e
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have he := hc x
      rw [sum_insert hj, sum_eq_zero (fun k hk => by rw [hs k hk, zero_mul]), add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right hx
    · exact hs i hi

theorem nonzero_row {s : Finset R} {a : R → X → ℝ} (h : Free s a)
    {j} (hj : j ∈ s) : ∃ x, a j x ≠ 0 := by
  classical
  by_contra! hab
  have hn := h (fun i => if j = i then 1 else 0) (by intro x; simp [ite_mul, hj, hab]) j hj
  simp at hn

theorem persist (s : Finset R) (a : ℕ → R → X → ℝ) (hp : ∀ i x, Pol (fun t => a t i x))
    (h : Free s (a 0)) : Late (fun t => Free s (a t)) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => exact ⟨0, by simp [Free]⟩
  | @insert j s hj ih =>
    obtain ⟨x,hx⟩ := nonzero_row h (mem_insert_self j s)
    obtain ⟨n,hn⟩ := (hp j x).late hx
    obtain ⟨m,hm⟩ := ih (fun t => elim (a t) j x)
      (fun i z => ((hp j x).mul (hp i z)).sub ((hp i x).mul (hp j z)))
      ((pivot hj hx).mp h)
    exact ⟨max n m, fun t ht => (pivot hj (hn t (by omega))).mpr (hm t (by omega))⟩

theorem free_bound {s : Finset R} (t : Finset X) {a : R → X → ℝ}
    (h : Free s a) (hz : ∀ i ∈ s, ∀ x ∉ t, a i x = 0) : s.card ≤ t.card := by
  classical
  induction s using Finset.induction_on generalizing a t with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨x, hx⟩ := nonzero_row h (mem_insert_self j s)
    have hxt : x ∈ t := by by_contra e; exact hx (hz j (by simp) x e)
    have le := ih (t.erase x) ((pivot hj hx).mp h) (by
      intro i hi z he
      by_cases e : z = x
      · subst z; unfold elim; ring
      · have hz' : z ∉ t := fun ht => he (mem_erase.mpr ⟨e, ht⟩)
        simp [elim, hz i (mem_insert_of_mem hi) z hz', hz j (mem_insert_self j s) z hz'])
    rw [card_insert_of_notMem hj]
    have hc := card_erase_add_one hxt
    omega

end
end Nets
