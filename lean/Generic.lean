import Tangent

namespace Nets
open Finset
noncomputable section
theorem late_all {T : Type} (s : Finset T) (p : T → ℕ → Prop) (h : ∀ i ∈ s, Late (p i)) :
    Late (fun n => ∀ i ∈ s, p i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := h i (by simp)
    obtain ⟨n,hn⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨max m n, fun t ht j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact hm t (by omega)
    · exact hn t (by omega) j hj

/-- Maximize the number of simultaneous finite tests. -/
theorem generic {T M L : Type} [Fintype T] [Nonempty M]
    (step : M → L → ℕ → M) (good : T → M → Prop)
    (hp : ∀ i A l n, good i (step A l n) → Late (fun t => good i (step A l t)))
    (hz : ∀ A l, step A l 0 = A) :
    ∃ A, ∀ i l n, good i (step A l n) → good i A := by
  classical
  let U := (univ : Finset T).powerset.filter (fun s => ∃ A, ∀ i ∈ s, good i A)
  have he : (∅ : Finset T) ∈ U := by simp [U]
  obtain ⟨s,hs,hm⟩ := U.exists_max_image card ⟨_,he⟩
  obtain ⟨A,hA⟩ := (mem_filter.mp hs).2
  refine ⟨A, fun i l n hn => ?_⟩
  by_cases hi : i ∈ s
  · exact hA i hi
  have ht : Late (fun t => ∀ j ∈ insert i s, good j (step A l t)) := by
    apply late_all (insert i s) (fun j t => good j (step A l t))
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hp _ _ _ _ hn
    · exact hp j A l 0 (by rw [hz]; exact hA j hj)
  obtain ⟨m,h⟩ := ht
  have hc := hm (insert i s) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    step A l m, h m le_rfl⟩)
  rw [card_insert_of_notMem hi] at hc
  omega

variable {K J H I B : Type} [Fintype K] [Fintype B]
abbrev Params (I B J : Type) := (I → Pt B) × Pt J

def equations (p : H → Pt K) (v : H → B → Pt K)
    (h : I → H) (A : J → K → ℕ) (r : I × J) (z : Params I B J) :=
  project A (flat (p (h r.1)) (v (h r.1)) (z.1 r.1)) r.2 - z.2 r.2

open scoped Classical in
def stepA (A : J → K → ℕ) (l : J × K) (t : ℕ) : J → K → ℕ :=
  fun j k => A j k + if j = l.1 ∧ k = l.2 then t else 0

open scoped Classical in
def drift (p : H → Pt K) (v : H → B → Pt K) (h : I → H) (l : J × K)
    (r : I × J) (z : Params I B J) : ℝ :=
  if r.2 = l.1 then flat (p (h r.1)) (v (h r.1)) (z.1 r.1) l.2 else 0

open scoped Classical in
theorem shift (A : J → K → ℕ) (l : J × K) (t : ℕ) (x : Pt K) (j : J) :
    project (stepA A l t) x j = project A x j + (t:ℝ) * (if j = l.1 then x l.2 else 0) := by
  classical
  unfold project stepA
  simp only [Nat.cast_add,add_mul,sum_add_distrib]
  by_cases he : j = l.1
  · simp [he, ite_mul]
  · simp [he]

theorem eq_shift (p : H → Pt K) (v : H → B → Pt K) (h : I → H)
    (A : J → K → ℕ) (l : J × K) (t : ℕ) :
    equations p v h (stepA A l t) =
      fun r z => equations p v h A r z + (t:ℝ) * drift p v h l r z := by
  classical
  funext r z
  unfold equations drift
  rw [shift]; ring

theorem stableFamily {Z : Type} [Fintype Z] (U : Z → Type) [∀ i, Fintype (U i)] [Fintype J] [Fintype H] [Nonempty J]
    (p : H → Pt K) (v : H → B → Pt K) (P : Finset (Pt K)) :
    ∃ A : J → K → ℕ, Set.InjOn (project A) ↑P ∧
      ∀ i (h : U i → H) (s : Finset (U i × J)) l n,
        Free s (equations p v h (stepA A l n)) → Free s (equations p v h A) := by
  classical
  let T := (Σ i : Z, (U i → H) × Finset (U i × J)) ⊕ (P × P)
  let good (w : T) (A : J → K → ℕ) := match w with
    | .inl ⟨_,h,s⟩ => Free s (equations p v h A)
    | .inr (x,y) => project A (x:Pt K) ≠ project A (y:Pt K)
  have hz : ∀ A l, stepA (J:=J) (K:=K) A l 0 = A := by intros; funext j k; simp [stepA]
  have hp : ∀ i A l n, good i (stepA A l n) → Late (fun t => good i (stepA A l t)) := by
    rintro (⟨i,h,s⟩|⟨x,y⟩) A l n hn
    · change Free s (equations p v h (stepA A l n)) at hn
      let f t := equations p v h (stepA A l (n+t))
      have pol : ∀ i z, Pol (fun t => f t i z) := by
        intro i z
        simp only [f,eq_shift,Nat.cast_add,add_mul,← add_assoc]
        exact pol_line _ _
      obtain ⟨m, hm⟩ := persist s f pol hn
      refine ⟨n+m, fun t ht => ?_⟩
      have hh := hm (t-n) (by omega)
      dsimp [f] at hh
      rw [Nat.add_sub_of_le (show n ≤ t by omega)] at hh
      exact hh
    · change project (stepA A l n) x.val ≠ project (stepA A l n) y.val at hn
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      let f (t : ℕ) := project (stepA A l t) x.val j - project (stepA A l t) y.val j
      have pol : Pol f := by
        unfold f; simp only [shift]; exact (pol_line _ _).sub (pol_line _ _)
      obtain ⟨m,hm⟩ := pol.late (b:=n) (sub_ne_zero.mpr hj)
      exact ⟨m, fun t ht e => hm t ht (sub_eq_zero.mpr (congrFun e j))⟩
  obtain ⟨A,hA⟩ := generic stepA good hp hz
  refine ⟨A, ?_, fun i h s l n => hA (.inl ⟨i,h,s⟩) l n⟩
  intro x hx y hy e
  funext k
  let j := Classical.arbitrary J
  by_contra hne
  have hh : project (stepA A (j,k) 1) x ≠ project (stepA A (j,k) 1) y := by
    intro he
    have hv := congrFun he j
    simp [shift,e] at hv
    exact hne hv
  exact hA (.inr (⟨x,hx⟩, ⟨y,hy⟩)) (j,k) 1 hh e

theorem stable [Fintype I] [Fintype J] [Fintype H] [Nonempty J]
    (p : H → Pt K) (v : H → B → Pt K) (P : Finset (Pt K)) :
    ∃ A : J → K → ℕ, Set.InjOn (project A) ↑P ∧
      ∀ (h : I → H) (s : Finset (I × J)) l n,
        Free s (equations p v h (stepA A l n)) → Free s (equations p v h A) := by
  obtain ⟨A,ha,h⟩ := stableFamily (J:=J) (fun _ : Unit => I) p v P
  exact ⟨A,ha,h ()⟩

end
end Nets

