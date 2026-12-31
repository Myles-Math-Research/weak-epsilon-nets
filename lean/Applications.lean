import Clipping

namespace Nets
open Finset
noncomputable section
open scoped Classical

/-- The scalar step for the partial graphs. The mean boundary loss is
    supplied by the separate four-variable integral in the paper. -/
theorem centred (L u incid : ℝ)
    (he : u^2 * (L - (5/54)*u) ≤ incid) :
    (u*L + 12*(9/80*L^2 - 5/324*(u - 27/10*L)^2)) * u ≤ 2 * incid := by
  linarith

theorem sharp_six {q : ℕ} (G : Finset (Label 2 q)) (W : Finset (Box 2 q))
    (D : Label 2 q → Finset (Box 2 q)) (hd : ∀ h ∈ G, D h ⊆ W)
    (closed : Mixed G W) (P : Finset (Pt (Coords 2))) (hp : P.Nonempty)
    (inside : ∀ h ∈ G, ∀ x ∈ D h, vertex h x ∈ P)
    (L : ℝ) (hl : 0 ≤ L) (hW : 0 < W.card)
    (cardG : (G.card:ℝ) = W.card*L) (cardP : (P.card:ℝ) ≤ W.card*L)
    (inc : (W.card:ℝ)^2 * (L - (5/54)*W.card) ≤ ((∑ h ∈ G, (D h).card : ℕ) : ℝ)) :
    Hard 6 (2*L) (9/80*L^2 - 5/324*((W.card:ℝ) - 27/10*L)^2) := by
  apply clipped_bound G W D hd closed P hp inside _ _ (by positivity) hW (by linarith)
  rw [cardG]
  norm_num only [dim, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,Nat.cast_ofNat]
  exact centred _ _ _ inc

variable {X I : Type}
def weight (P : Finset X) (w : X → ℝ) (C : Set X) : ℝ :=
  ∑ x ∈ P, if x ∈ C then w x else 0

theorem uniform_fractional (P : Finset X) (hne : P.Nonempty) (R : ℝ) (hr : 0 ≤ R)
    (C : I → Set X) (heavy : ∀ i, (P.card:ℝ) ≤ R * (P.filter (· ∈ C i)).card) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x ∈ P, w x = R ∧ ∀ i, 1 ≤ weight P w (C i) := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hne
  refine ⟨fun _ => R/P.card, fun _ => div_nonneg hr hp.le, ?_, fun i => ?_⟩
  · rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  · unfold weight
    rw [← sum_filter, sum_const,nsmul_eq_mul, ← mul_div_assoc,le_div_iff₀ hp,one_mul,mul_comm]
    exact heavy i

/-- Strict p > (h-1)r, allowing the inclusive heaviness convention. -/
theorem p_h (P : Finset X) (hne : P.Nonempty) (A : Finset I) (h : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hp : (h:ℝ)*r < A.card) (C : I → Set X)
    (heavy : ∀ i ∈ A, (P.card:ℝ) ≤ r * (P.filter (· ∈ C i)).card) :
    ∃ x ∈ P, h < (A.filter (fun i => x ∈ C i)).card := by
  by_contra! he
  have h1 : (∑ i ∈ A, (P.filter (· ∈ C i)).card) ≤ P.card * h := by
    have eq (i) : (P.filter (· ∈ C i)).card = ∑ x ∈ P, if x ∈ C i then 1 else (0:ℕ) := by
      simp
    simp_rw [eq]
    rw [sum_comm]
    refine (sum_bound _ _ (fun _ => h) ?_).trans (by simp)
    intro x hx
    simpa using he x hx
  have h2 : (A.card:ℝ)*P.card ≤ r*((∑ i ∈ A, (P.filter (· ∈ C i)).card : ℕ) : ℝ) := by
    have aux (B : Finset I) (hb : B ⊆ A) :
        (B.card:ℝ)*P.card ≤ r*((∑ i ∈ B, (P.filter (· ∈ C i)).card : ℕ) : ℝ) := by
      induction B using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have he' := ih (Subset.trans (subset_insert _ _) hb)
        have hi' := heavy i (hb (mem_insert_self i s))
        rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_add,Nat.cast_one]
        linarith
    exact aux A (subset_refl _)
  have h3 : ((∑ i ∈ A, (P.filter (· ∈ C i)).card : ℕ) : ℝ) ≤ (P.card:ℝ)*h := by exact_mod_cast h1
  have hx : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hne
  linarith [mul_lt_mul_of_pos_right hp hx,mul_le_mul_of_nonneg_left h3 hr]

end
end Nets
