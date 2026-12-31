import Interval

namespace Nets
open Finset
open scoped Classical
noncomputable section

variable {k L : ℕ}
def sizeQ (k L : ℕ) := 4*k^2 + 2*k + L + 2

def pack (L : ℕ) (x : Pair k) : Box 2 (sizeQ k L) :=
  fun i => if i = 0 then ⟨x.1.val,by unfold sizeQ; omega⟩
           else ⟨x.2.val,by unfold sizeQ; omega⟩

theorem pack_inj (k L : ℕ) : Function.Injective (pack (k:=k) L) := by
  intro x y e
  have h (i) := congrArg Fin.val (congrFun e i)
  apply Prod.ext
  · exact Fin.ext (by simpa [pack] using h 0)
  · exact Fin.ext (by simpa [pack] using h 1)

def boxSet (k L : ℕ) := univ.image (pack (k:=k) L)

theorem box_iff (x : Box 2 (sizeQ k L)) :
    x ∈ boxSet k L ↔ ∀ i, (x i).val < 2*k+1 := by
  constructor
  · intro hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    intro i
    unfold pack
    split
    · exact a.1.isLt
    · exact a.2.isLt
  · intro hx
    refine mem_image.mpr ⟨(⟨(x 0).val,hx 0⟩,⟨(x 1).val,hx 1⟩),mem_univ _,?_⟩
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [pack]

def shiftB (a : Pair k) := 4*k^2 - k*(a.1.val+a.2.val)
def graph (z : Pair k × Fin L) : Label 2 (sizeQ k L) :=
  (pack L z.1,⟨shiftB z.1 + z.2.val,by
    have le : shiftB z.1 + z.2.val < sizeQ k L := by unfold sizeQ shiftB; omega
    exact le.trans_le (by nlinarith)⟩)

theorem graph_inj (k L : ℕ) : Function.Injective (@graph k L) := by
  intro a b e
  have eq := pack_inj k L (congrArg Prod.fst e)
  have eb := congrArg (fun h => h.2.val) e
  change shiftB a.1 + a.2.val = shiftB b.1 + b.2.val at eb
  rw [eq] at eb
  exact Prod.ext eq (Fin.ext (Nat.add_left_cancel eb))

def start (k : ℕ) {q : ℕ} (x : Box 2 q) := k*((x 0).val+(x 1).val)+2*k^2
def base (a x : Pair k) := shiftB a + a.1.val*x.1.val + a.2.val*x.2.val

theorem exact_shift (L : ℕ) (a x : Pair k) :
    (base a x : ℝ) - start k (pack L x) = centred_dot a x := by
  have hm : k*(a.1.val+a.2.val) ≤ 4*k^2 := by
    have : a.1.val+a.2.val ≤ 4*k := by omega
    nlinarith
  simp [base,shiftB,start,pack,centred_dot,centre,Nat.cast_sub hm]
  ring

theorem graph_eval (a x : Pair k) (c : Fin L) :
    ht (graph (a,c)) (pack L x) = base a x + c.val := by
  simp [ht,graph,base,pack,show (univ : Finset (Fin 2)) = {0,1} by decide]
  ring

def gs (k L : ℕ) := univ.image (@graph k L)
def points (k L : ℕ) := univ.image (fun z : Pair k × Fin L =>
  moment (grid (pack L z.1) (start k (pack L z.1)+z.2.val)))
def valid (k L : ℕ) (h : Label 2 (sizeQ k L)) :=
  (boxSet k L).filter (fun x => start k x ≤ ht h x ∧ ht h x < start k x + L)

theorem pack_mixed (k L : ℕ) : Mixed (gs k L) (boxSet k L) := by
  intro h hh x hx J
  obtain ⟨a,_,rfl⟩ := mem_image.mp hh
  have ha : (graph a).1 ∈ boxSet k L := mem_image_of_mem _ (mem_univ _)
  apply (box_iff _).mpr
  intro i
  split
  · exact (box_iff _).mp hx i
  · exact (box_iff _).mp ha i

theorem inside (h : Label 2 (sizeQ k L)) (x) (hx : x ∈ valid k L h) :
    vertex h x ∈ points k L := by
  obtain ⟨hx,he,hl⟩ := mem_filter.mp hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨(p,⟨ht h (pack L p) - start k (pack L p),by omega⟩),mem_univ _,?_⟩
  simp only [Nat.add_sub_of_le he, vertex]


theorem sum_each (a : Pair k) (L : ℕ) :
    (Fintype.card (Pair k):ℝ) * L ≤
      (∑ c : Fin L, ((valid k L (graph (a,c))).card:ℝ)) + ∑ x, |centred_dot a x| := by
  have one (x : Pair k) : (L:ℝ) ≤
      (∑ c : Fin L, if start k (pack L x) ≤ ht (graph (a,c)) (pack L x) ∧
        ht (graph (a,c)) (pack L x) < start k (pack L x) + L then (1:ℝ) else 0)
      + |centred_dot a x| := by
    rw [← exact_shift L]
    simp only [graph_eval]
    exact interval _ _ _
  have le := sum_mono_R univ _ _ (fun x _ => one x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_comm] at le
  apply le.trans_eq
  congr 1
  apply sum_congr rfl
  intro c _
  unfold valid boxSet
  rw [← sum_boole, sum_image (pack_inj k L).injOn]

theorem grid_realized (k L : ℕ) (hl : 0 < L) : GridRealization k L := by
  have count : (boxSet k L).card = Fintype.card (Pair k) :=
    (card_image_of_injective _ (pack_inj k L)).trans card_univ
  refine ⟨sizeQ k L,gs k L,boxSet k L,valid k L,points k L,fun _ _ => filter_subset _ _,
    pack_mixed k L,?_,fun h _ => inside h,?_,?_,?_,?_⟩
  · let v : Digit k := ⟨0,by omega⟩
    exact ⟨_,mem_image_of_mem _ (mem_univ ((v,v), (⟨0,hl⟩ : Fin L)))⟩
  · rw [count]
    simp only [Pair,Digit,Fintype.card_prod,Fintype.card_fin,width]
    push_cast
    ring
  · rw [count,gs,card_image_of_injective _ (graph_inj k L),card_univ,
      Fintype.card_prod,Fintype.card_fin]
  · rw [count]
    exact card_image_le.trans (by rw [card_univ,Fintype.card_prod,Fintype.card_fin])
  · rw [count,gs,sum_image (graph_inj k L).injOn,Fintype.sum_prod_type,total_finite]
    have h := sum_mono_R univ _ _ (fun a _ => sum_each (k:=k) a L)
    rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at h
    rw [sq,mul_assoc]
    push_cast
    exact h

/-- No incidence, averaging or geometric hypotheses remain. -/
theorem six_constant (r : ℝ) (hr : 2 ≤ r) : Hard 6 r (r^2/15-r) :=
  explicit_six grid_realized r hr

end
end Nets
