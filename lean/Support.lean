import Charts
namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {s q : ℕ}

def score (a : Pt (Row s)) (X : Pt (Coords s)) :=
  ∑ i, ∑ j, a i * a j * X (i,j)

def dot (a p : Pt (Row s)) := ∑ i, a i * p i

theorem square (a p : Pt (Row s)) : score a (moment p) = dot a p ^ 2 := by
  unfold score dot moment
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mix (a : Pt (Row s)) (X Y : Pt (Coords s)) (t : ℝ) :
    score a (fun k => t*X k + (1-t)*Y k) = t * score a X + (1-t)*score a Y := by
  unfold score
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The dual support statement. Kernel tests that annihilate the moment
    simultaneously annihilate at least one input in the chosen hull. -/
theorem support {W : Type} (p : W → Pt (Row s)) (S : Finset W)
    {X} (hx : X ∈ hull (fun w => moment (p w)) S) :
    ∃ w ∈ S, ∀ a, score a X = 0 → dot a (p w) = 0 := by
  let C : Set (Pt (Coords s)) := {Z | (∀ a, 0 ≤ score a Z) ∧
    ∃ w ∈ S, ∀ a, score a Z = 0 → dot a (p w) = 0}
  have hg (w) (hw : w ∈ S) : moment (p w) ∈ C :=
    ⟨fun a => by rw [square]; exact sq_nonneg _,
      w,hw,fun a ha => by rw [square] at ha; exact eq_zero_of_pow_eq_zero ha⟩
  have hc : convexR C := by
    rintro Y ⟨hy,w,hw,h⟩ Z ⟨hz,u,hu,k⟩ t ht ht'
    have hn := sub_nonneg.mpr ht'
    constructor
    · intro a
      rw [mix]
      exact add_nonneg (mul_nonneg ht (hy a)) (mul_nonneg hn (hz a))
    · rcases ht.eq_or_lt with e|e
      · refine ⟨u,hu,fun a ha => k a ?_⟩
        simpa [mix,←e] using ha
      · refine ⟨w,hw,fun a ha => h a ?_⟩
        rw [mix] at ha
        by_contra he
        have hpos := mul_pos e (lt_of_le_of_ne (hy a) (Ne.symm he))
        exact (ne_of_gt (add_pos_of_pos_of_nonneg hpos (mul_nonneg hn (hz a)))) ha
  exact (hx C hc hg).2

def normal (h : Label s q) : Pt (Row s)
  | none => h.2.val
  | some none => -1
  | some (some i) => (h.1 i).val

theorem test (h : Label s q) (x : Box s q) (y : ℕ) :
    dot (normal h) (grid x y) = 0 ↔ ht h x = y := by
  have e : dot (normal h) (grid x y) = (ht h x : ℝ) - y := by
    simp only [dot,Row,Fintype.sum_option,normal,grid,ht,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
    ring
  rw [e,sub_eq_zero,Nat.cast_inj]

def labels (X : Pt (Coords s)) : Finset (Label s q) :=
  univ.filter (fun h => score (normal h) X = 0)

def common (L : Finset (Label s q)) : Finset (Box s q) :=
  univ.filter (fun x => ∀ h ∈ L, ∀ g ∈ L, ht h x = ht g x)

theorem replace_point (h : Label s q) (S : Finset (Box s q)) {X}
    (hx : X ∈ hull (vertex h) S) :
    h ∈ labels X ∧ ∃ x ∈ S, x ∈ common (labels X : Finset (Label s q)) := by
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_univ _,hx {Z | score (normal h) Z = 0} ?_ ?_⟩
    · intro Y hy Z hz t _ _
      change score (normal h) Y = 0 at hy
      change score (normal h) Z = 0 at hz
      simp [mix,hy,hz]
    · intro w _
      change score (normal h) (moment (grid w (ht h w))) = 0
      rw [square, (test h w _).mpr rfl, zero_pow (by decide : (2:ℕ) ≠ 0)]
  · obtain ⟨x,hs,hh⟩ := support (fun w => grid w (ht h w)) S hx
    refine ⟨x,hs,mem_filter.mpr ⟨mem_univ _,fun a ha b hb => ?_⟩⟩
    exact ((test a _ _).mp (hh _ (mem_filter.mp ha).2)).trans
      ((test b _ _).mp (hh _ (mem_filter.mp hb).2)).symm

end
end Nets
