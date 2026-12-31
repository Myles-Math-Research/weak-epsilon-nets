import Generic
namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {K H B I J : Type} [Fintype K] [Fintype B] [Fintype I] [Fintype J]

omit [Fintype J] in
theorem project_flat (A : J → K → ℕ) (p : Pt K) (v : B → Pt K) (w : Pt B) (j : J) :
    project A (flat p v w) j = project A p j + ∑ b, w b * project A (v b) j := by
  simp only [project,flat,mul_add,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem free_factor {R X T : Type} [Fintype T] (s : Finset R) (a : R → X → ℝ)
    (b : R → T → ℝ) (w : X → T → ℝ) (hf : ∀ r x, a r x = ∑ t, w x t * b r t)
    (h : Free s a) : s.card ≤ Fintype.card T := by
  have fr : Free s b := by
    intro c hc
    apply h c
    intro x
    simp only [hf,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    calc
      _ = w x t * ∑ r ∈ s, c r * b r t := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hc,mul_zero]
  simpa using free_bound univ fr (by simp)

variable (p : H → Pt K) (v : H → B → Pt K)
  (h : I → H) (A : J → K → ℕ) (z₀ : Params I B J)

omit [Fintype I] [Fintype J] in
theorem eq_difference (hz : ∀ r, equations p v h A r z₀ = 0) (r : I × J) (z : Params I B J) :
    equations p v h A r z = (z₀.2 r.2 - z.2 r.2) +
      ∑ b, (z.1 r.1 b - z₀.1 r.1 b) * project A (v (h r.1) b) r.2 := by
  have he := hz r
  simp only [equations, project_flat, sub_mul, sum_sub_distrib] at he ⊢
  linarith

theorem dependency (hz : ∀ r, equations p v h A r z₀ = 0)
    (hc : Fintype.card J + Fintype.card I * Fintype.card B <
      Fintype.card I * Fintype.card J) : ¬ Free univ (equations p v h A) := by
  intro hf
  let mat (r : I × J) : (J ⊕ I × B) → ℝ := Sum.elim
    (fun j => if j = r.2 then 1 else 0)
    (fun ib => if ib.1 = r.1 then project A (v (h r.1) ib.2) r.2 else 0)
  let w (z : Params I B J) : (J ⊕ I × B) → ℝ :=
    Sum.elim (fun j => z₀.2 j - z.2 j) (fun ib => z.1 ib.1 ib.2 - z₀.1 ib.1 ib.2)
  have eq : ∀ r z, equations p v h A r z = ∑ t, w z t * mat r t := by
    intro r z
    rw [eq_difference p v h A z₀ hz, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [w,mat,mul_ite]
  have le := free_factor _ _ mat w eq hf
  simp only [card_univ,Fintype.card_sum,Fintype.card_prod] at le
  exact hc.not_ge le

def pre (i : I) := flat (p (h i)) (v (h i)) (z₀.1 i)

omit [Fintype I] in
theorem weight_rel (hz : ∀ r, equations p v h A r z₀ = 0)
    (s : Finset (I × J)) (c : I × J → ℝ) (hc : Relation s (equations p v h A) c)
    (hg : ∀ l, ∑ i ∈ s, c i * drift p v h l i z₀ = 0) (k : K) :
    Relation s (equations p v h A) (fun r => c r * pre p v h z₀ r.1 k) := by
  intro z
  let x i := pre p v h z₀ i k
  let b (j : J) := z₀.2 j - z.2 j
  let z' : Params I B J :=
    (fun i u => z₀.1 i u + x i * (z.1 i u - z₀.1 i u), z₀.2)
  have eq (r : I × J) : x r.1 * equations p v h A r z =
      equations p v h A r z' + ∑ j, b j * drift p v h (j,k) r z₀ := by
    rw [eq_difference p v h A z₀ hz,eq_difference p v h A z₀ hz r z']
    simp [z',drift,b,mul_ite,mul_add,mul_sum,mul_assoc,x,pre,add_comm]
    ring
  calc
    _ = (∑ i ∈ s, c i * equations p v h A i z') +
        ∑ i ∈ s, ∑ j, b j * (c i * drift p v h (j,k) i z₀) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      change c i * x i.1 * equations p v h A i z = _
      rw [mul_assoc,eq,mul_add,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hc z',zero_add,sum_comm]; simp_rw [← mul_sum, hg, mul_zero, sum_const_zero]


theorem collision_dep (hz : ∀ r, equations p v h A r z₀ = 0)
    (hd : ¬ Free univ (equations p v h A))
    (hm : ∀ (s : Finset (I × J)) l n, Free s (equations p v h (stepA A l n)) →
        Free s (equations p v h A)) : ¬ Function.Injective (pre p v h z₀) := by
  intro inj
  obtain ⟨s,c,⟨j,hj⟩,hc,hn,hf⟩ := circuit _ hd
  have hg (l : J × K) : ∑ i ∈ s, c i * drift p v h l i z₀ = 0 := by
    apply tangent hj (hn j hj) hf hc _ hz
    intro n hfr
    rw [← eq_shift] at hfr
    have e := hm s l n hfr c hc j hj
    exact hn j hj e
  have same (i) (hi : i ∈ s) : i.1 = j.1 := by
    apply inj
    funext k
    let b (r : I × J) := c r * (pre p v h z₀ r.1 k - pre p v h z₀ j.1 k)
    have hb : Relation s (equations p v h A) b := by
      intro z
      calc
        _ = (∑ r ∈ s, c r * pre p v h z₀ r.1 k * equations p v h A r z) -
            pre p v h z₀ j.1 k * ∑ r ∈ s, c r * equations p v h A r z := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by unfold b; ring
        _ = 0 := by rw [weight_rel p v h A z₀ hz s c hc hg k z, hc z]; ring
    have he := rel_unique hj (hf _ (erase_ssubset hj)) hb (by simp [b]) i hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hn i hi))
  let z' : Params I B J := (z₀.1, fun u => z₀.2 u - if u = j.2 then 1 else 0)
  have eq (r : I × J) : equations p v h A r z' = if r.2 = j.2 then 1 else 0 := by
    rw [eq_difference p v h A z₀ hz]
    simp [z']
  have e := hc z'
  rw [sum_eq_single j] at e
  · exact hn j hj (by simpa [eq] using e)
  · intro i hi hne
    have hs : i.2 ≠ j.2 := fun h2 => hne (Prod.ext (same i hi) h2)
    simp [eq,hs]
  · simp [hj]

theorem collision (hz : ∀ r, equations p v h A r z₀ = 0)
    (hd : Fintype.card J + Fintype.card I * Fintype.card B <
      Fintype.card I * Fintype.card J)
    (hm : ∀ (s : Finset (I × J)) l n, Free s (equations p v h (stepA A l n)) →
        Free s (equations p v h A)) : ¬ Function.Injective (pre p v h z₀) := by
  exact collision_dep p v h A z₀ hz (dependency p v h A z₀ hz hd) hm

theorem projection : Projection := by
  intro K H _ _ d hd p v P
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨A,ha,hm⟩ := stable (I:=Fin (d+1)) (J:=Fin d) p v P
  refine ⟨A,ha,fun y S hs => ?_⟩
  by_contra! he
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (d+1)) (β:=↥S)
    (by simp; omega)
  have hh (i : Fin (d+1)) := (hs (e i) (e i).property).1
  unfold OnFlats at hh
  choose h w hw using hh
  let z : Params (Fin (d+1)) (Fin (d-1)) (Fin d) := (w,y)
  have hz : ∀ r, equations p v h A r z = 0 := by
    intro r
    have ey := (hs (e r.1) (e r.1).property).2
    unfold equations
    change project A (flat (p (h r.1)) (v (h r.1)) (w r.1)) r.2 - y r.2 = 0
    rw [← hw, ey, sub_self]
  have hc : d + (d+1)*(d-1) < (d+1)*d := by
    cases d with
    | zero => omega
    | succ d => simp only [Nat.succ_sub_one]; nlinarith
  apply collision p v h A z hz (by simpa only [Fintype.card_fin] using hc) (hm h)
  intro i j hij
  apply e.injective
  apply Subtype.ext
  rw [hw,hw]
  exact hij

end
end Nets

