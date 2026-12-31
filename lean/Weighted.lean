import Budgets

namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {K H B I J : Type} [Fintype K] [Fintype B] [Fintype I] [Fintype J]

/-- Dimension count with a different number of parameters at each source. -/
theorem sparse_count (p : H → Pt K) (v : H → B → Pt K) (T : H → Finset B)
    (hv : ∀ a b, b ∉ T a → ∀ k, v a b k = 0)
    (h : I → H) (A : J → K → ℕ) (z₀ : Params I B J)
    (hz : ∀ r, equations p v h A r z₀ = 0) (hf : Free univ (equations p v h A)) :
    Fintype.card I * Fintype.card J ≤ Fintype.card J + ∑ i, (T (h i)).card := by
  let U := Σ i, ↥(T (h i))
  let mat (r : I × J) : (J ⊕ U) → ℝ := Sum.elim
    (fun j => if j = r.2 then 1 else 0)
    (fun ib => if ib.1 = r.1 then project A (v (h r.1) ib.2.val) r.2 else 0)
  let w (z : Params I B J) : (J ⊕ U) → ℝ := Sum.elim
    (fun j => z₀.2 j - z.2 j) (fun ib => z.1 ib.1 ib.2.val - z₀.1 ib.1 ib.2.val)
  have eq : ∀ r z, equations p v h A r z = ∑ t, w z t * mat r t := by
    rintro ⟨i,j⟩ z
    rw [eq_difference p v h A z₀ hz,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [mat,w,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero,mul_one]
    rw [sum_eq_single i]
    · simp only [ite_true,sum_ite_eq',mem_univ]
      congr 1
      symm
      refine (sum_finset_coe (fun b => (z.1 i b-z₀.1 i b) * project A (v (h i) b) j) (T (h i))).trans ?_
      apply sum_subset (subset_univ _)
      intro b _ hb
      simp [project,hv _ _ hb]
    · intro k _ hk
      simp [hk]
    · simp
  simpa only [card_univ,Fintype.card_sum,Fintype.card_prod,U,
    Fintype.card_sigma,Fintype.card_coe] using free_factor _ _ mat w eq hf

theorem weighted_projection [Fintype H] (d : ℕ) (hd : 0 < d) (hb : Fintype.card B = d-1)
    (p : H → Pt K) (v : H → B → Pt K) (T : H → Finset B)
    (hv : ∀ a b, b ∉ T a → ∀ k, v a b k = 0) (P : Finset (Pt K)) :
    ∃ A : Fin d → K → ℕ, Set.InjOn (project A) ↑P ∧
      ∀ (y : Pt (Fin d)) (S : Finset (Pt K)) (c : Pt K → ℕ),
        (∀ x ∈ S, project A x = y ∧
          ∃ a u, x = flat (p a) (v a) u ∧ c x + (T a).card ≤ d) →
        ∑ x ∈ S, c x ≤ d := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨A,ha,hm⟩ := stableFamily (J:=Fin d) (fun n : Fin (d+2) => Fin n.val) p v P
  refine ⟨A,ha, fun y S c hs => ?_⟩
  have aux (n : ℕ) (hn : n ≤ d+1) (e : Fin n ↪ ↥S) :
      n*d ≤ d + n*(d-1) ∧ ∑ i, c (e i) ≤ d := by
    have he (i : Fin n) := (hs (e i) (e i).property).2
    choose h w hw hc using he
    let z : Params (Fin n) B (Fin d) := (w,y)
    have hz : ∀ r, equations p v h A r z = 0 := by
      intro r
      have ey := (hs (e r.1) (e r.1).property).1
      unfold equations
      change project A (flat (p (h r.1)) (v (h r.1)) (w r.1)) r.2 - y r.2 = 0
      rw [← hw,ey,sub_self]
    have hi : Function.Injective (pre p v h z) := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      rw [hw,hw]
      exact hij
    have hf : Free univ (equations p v h A) :=
      by_contra fun hnf => collision_dep p v h A z hz hnf (hm ⟨n,by omega⟩ h) hi
    have count := sparse_count p v T hv h A z hz hf
    have size := sum_bound univ _ (fun _ => d) (fun i _ => hc i)
    have size' := sum_bound univ (fun i => (T (h i)).card) (fun _ => d-1)
      (fun i _ => (card_le_univ _).trans_eq hb)
    simp only [Fintype.card_fin,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at count size size'
    constructor <;> omega
  have hs' : S.card ≤ d := by
    by_contra! he
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (d+1)) (β:=↥S)
      (by simp; omega)
    have bad := (aux _ le_rfl e).1
    rw [Nat.mul_sub_left_distrib,mul_one] at bad
    have : d+1 ≤ (d+1)*d := by nlinarith
    omega
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  have eq := Fintype.sum_equiv e (fun x => c x.val)
    (fun i => c (e.symm i).val) (by simp)
  exact le_trans (le_of_eq ((sum_finset_coe c S).symm.trans eq)) (aux _ (by omega) e.symm.toEmbedding).2

end
end Nets
