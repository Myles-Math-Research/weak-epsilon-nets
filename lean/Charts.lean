import Transfer

namespace Nets
open Finset
noncomputable section
open scoped Classical

abbrev Box (s q : ℕ) := Fin s → Fin q
abbrev Label (s q : ℕ) := Box s q × Fin (q^2)
abbrev Row (s : ℕ) := Option (Option (Fin s))
abbrev Coords (s : ℕ) := Row s × Row s
abbrev Inputs (s q : ℕ) := Box s q × Fin ((s+1)*q^2)
def tri (s : ℕ) := (univ : Finset (Fin s × Fin s)).filter (fun z => z.1 ≤ z.2)
abbrev Vars (s : ℕ) := Fin s ⊕ ↥(tri s)

variable {s q : ℕ}
theorem triangle {M : Type} [AddCommMonoid M] (f : Fin s → Fin s → M) :
    (∑ i, ∑ j, f i j) = ∑ z : ↥(tri s),
      (f z.val.1 z.val.2 + if z.val.1 = z.val.2 then 0 else f z.val.2 z.val.1) := by
  have e : (∑ i, ∑ j, f i j) =
      (∑ i, ∑ j, if i ≤ j then f i j else 0) +
      (∑ i, ∑ j, if i < j then f j i else 0) := by
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i ≤ j
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  let F := fun z : Fin s × Fin s => f z.1 z.2 + if z.1 = z.2 then 0 else f z.2 z.1
  have et : (∑ z : ↥(tri s), (f z.val.1 z.val.2 + if z.val.1 = z.val.2 then 0 else f z.val.2 z.val.1)) = ∑ z ∈ tri s, F z := sum_finset_coe F (tri s)
  rw [e, et, tri, sum_filter, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [F,h,h.le,h.ne]
  · simp [F,h]
  · simp [F,not_le.mpr h,not_lt.mpr h.le]

theorem vars_card (s : ℕ) : Fintype.card (Vars s) = dim s - 1 := by
  have eq := triangle (s:=s) (fun _ _ => (1:ℕ))
  let D := fun z : Fin s × Fin s => if z.1 = z.2 then (1:ℕ) else 0
  have hd : ∑ z : ↥(tri s), D z.val = s := by
    refine (sum_finset_coe D (tri s)).trans ?_
    rw [tri, sum_filter, Fintype.sum_prod_type]
    have e (i j : Fin s) : (if i ≤ j then D (i,j) else 0) = if i = j then 1 else 0 := by
      by_cases h : i = j <;> simp [D,h]
    simp only [e]
    simp
  have he : (∑ z : ↥(tri s), (1 + if z.val.1 = z.val.2 then 0 else 1 : ℕ)) +
      (∑ z : ↥(tri s), D z.val) = ∑ _z : ↥(tri s), (2:ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold D; split <;> decide
  rw [hd, ← eq] at he
  simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_fin, mul_one,Fintype.card_coe] at he
  simp only [Vars, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,dim]
  have ep : (s+1)*(s+2) = s*s + 3*s + 2 := by ring
  rw [ep]; omega

def moment (p : Pt (Row s)) : Pt (Coords s) := fun r => p r.1 * p r.2

def chartP (a : Pt (Row s)) := moment a
def chartV (a : Pt (Row s)) (b : Row s → Pt (Fin s)) : Vars s → Pt (Coords s) :=
  Sum.elim (fun i r => a r.1 * b r.2 i + a r.2 * b r.1 i)
    (fun z r => b r.1 z.val.1 * b r.2 z.val.2 +
      if z.val.1 = z.val.2 then 0 else b r.1 z.val.2 * b r.2 z.val.1)
def monomials (u : Pt (Fin s)) : Pt (Vars s) :=
  Sum.elim u (fun z => u z.val.1 * u z.val.2)

theorem chart (a : Pt (Row s)) (b : Row s → Pt (Fin s)) (u : Pt (Fin s)) :
    moment (fun r => a r + ∑ i, u i * b r i) = flat (chartP a) (chartV a b) (monomials u) := by
  funext r
  simp only [moment,flat,chartP,Fintype.sum_sum_type,chartV,monomials,Sum.elim_inl,Sum.elim_inr]
  have eq :
      (∑ i, u i * b r.1 i) * (∑ j, u j * b r.2 j) =
      ∑ z : ↥(tri s), u z.val.1 * u z.val.2 * (b r.1 z.val.1 * b r.2 z.val.2 +
        if z.val.1 = z.val.2 then 0 else b r.1 z.val.2 * b r.2 z.val.1) := by
    simp only [sum_mul, mul_sum]
    rw [triangle]
    exact sum_congr rfl fun z _ => by
      by_cases h : z.val.1 = z.val.2 <;> simp only [h, if_true, if_false] <;> ring
  have el : (∑ i, u i * (a r.1 * b r.2 i + a r.2 * b r.1 i)) =
      a r.1 * (∑ i, u i * b r.2 i) + a r.2 * (∑ i, u i * b r.1 i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [← eq,el]; ring

def ht (h : Label s q) (x : Box s q) : ℕ := h.2.val + ∑ i, (h.1 i).val * (x i).val

theorem height_lt (h : Label s q) (x : Box s q) : ht h x < (s+1)*q^2 := by
  have le : ∑ i, (h.1 i).val * (x i).val ≤ ∑ _ : Fin s, q^2 :=
    sum_bound _ _ _ fun i _ => by
      exact (Nat.mul_le_mul (h.1 i).isLt.le (x i).isLt.le).trans_eq (sq q).symm
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
  unfold ht
  rw [Nat.add_mul,one_mul,add_comm (s*q^2)]
  exact Nat.add_lt_add_of_lt_of_le h.2.isLt le

def grid (x : Box s q) (y : ℕ) : Pt (Row s)
  | none => 1
  | some none => y
  | some (some i) => (x i).val

def vertex (h : Label s q) (x : Box s q) := moment (grid x (ht h x))
def offset (h : Label s q) : Pt (Row s)
  | none => 1
  | some none => h.2.val
  | some (some _) => 0
def direction (h : Label s q) : Row s → Pt (Fin s)
  | none => fun _ => 0
  | some none => fun i => (h.1 i).val
  | some (some j) => fun i => if i = j then 1 else 0

theorem vertex_chart (h : Label s q) (x : Box s q) :
    ∃ w, vertex h x = flat (chartP (offset h)) (chartV (offset h) (direction h)) w := by
  let u : Pt (Fin s) := fun i => (x i).val
  have e : grid x (ht h x) = fun r => offset h r + ∑ i, u i * direction h r i := by
    funext r
    rcases r with _|(_|i) <;> simp [grid,offset,direction,ht,u,mul_ite,mul_comm]
  exact ⟨monomials u, by unfold vertex; rw [e]; exact chart _ _ _⟩
end
end Nets
