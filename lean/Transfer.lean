import Fibres

namespace Nets
open Finset
noncomputable section
open scoped Classical

theorem sum_bound {I : Type} (s : Finset I) (f g : I → ℕ) (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact Nat.add_le_add (h i (mem_insert_self i s)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem transfer : Transfer := by
  intro X Y H _ C f d hb N hn
  have he (h : H) : ∃ x : X, f x ∈ N ∧ x ∈ C h := by
    obtain ⟨_,hy,x,hx,rfl⟩ := hn h
    exact ⟨x,hy,hx⟩
  choose x hx using he
  let T (y : Y) := (univ.image x).filter (fun z => f z = y)
  refine ⟨N.biUnion T,?_,fun h => ⟨x h,mem_biUnion.mpr ⟨_,(hx h).1,?_⟩,(hx h).2⟩⟩
  · have hT (y : Y) : (T y).card ≤ d := by
      apply hb y
      intro z hz
      obtain ⟨hz,hf⟩ := mem_filter.mp hz
      obtain ⟨h,_,rfl⟩ := mem_image.mp hz
      exact ⟨⟨h,(hx h).2⟩,hf⟩
    refine card_biUnion_le.trans ((sum_bound _ _ (fun _ => d) (fun y _ => hT y)).trans ?_)
    simp [Nat.mul_comm]
  · exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),rfl⟩

variable {K J H B W : Type}

def hull (g : W → Pt K) (S : Finset W) : Set (Pt K) :=
  {x | ∀ C : Set (Pt K), convexR C → (∀ w ∈ S, g w ∈ C) → x ∈ C}

theorem hull_mem {g : W → Pt K} {S : Finset W} {w : W} (hw : w ∈ S) :
    g w ∈ hull g S := fun _ _ hc => hc w hw

theorem hull_convex (g : W → Pt K) (S : Finset W) : convexR (hull g S) := by
  intro x hx y hy a ha hb C hc hg
  exact hc x (hx _ hc hg) y (hy _ hc hg) a ha hb

theorem image_convex [Fintype K] (A : J → K → ℕ) (C : Set (Pt K)) (hc : convexR C) :
    convexR (project A '' C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a ha hb
  refine ⟨_, hc _ hx _ hy _ ha hb, ?_⟩
  funext j
  simp only [project, mul_add, sum_add_distrib]
  rw [mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

theorem flat_hull [Fintype B] (p : Pt K) (v : B → Pt K)
    (g : W → Pt K) (hg : ∀ w, ∃ u, g w = flat p v u) (S : Finset W)
    {x} (hx : x ∈ hull g S) : ∃ u, x = flat p v u := by
  apply hx {z | ∃ u, z = flat p v u} _ (fun w _ => hg w)
  rintro _ ⟨u,rfl⟩ _ ⟨w,rfl⟩ a _ _
  refine ⟨fun b => a * u b + (1-a)*w b, ?_⟩
  funext k
  simp only [flat,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

theorem lower_transfer [Fintype H] [Fintype K] [Fintype W] [Fintype B]
    (d : ℕ) (hd : 0 < d) (r t : ℝ) (hr : 0 ≤ r) (P : Finset (Pt K)) (hne : P.Nonempty)
    (p : H → Pt K) (v : H → B → Pt K) (hdim : Fintype.card B = d-1)
    (g : H → W → Pt K) (hg : ∀ h w, ∃ u, g h w = flat (p h) (v h) u)
    (T : H → Finset W → Prop) (hin : ∀ h S, T h S → ∀ w ∈ S, g h w ∈ P)
    (hinj : ∀ h, Function.Injective (g h)) (ht : ∀ h S, T h S → (P.card : ℝ) ≤ r * S.card)
    (cost : ∀ M : Finset (Pt K), (∀ h S, T h S → Hits M (hull (g h) S)) →
       d * t ≤ (M.card : ℝ)) : Hard d r t := by
  let e := Fintype.equivFinOfCardEq hdim
  let v' := fun h (b : Fin (d-1)) => v h (e.symm b)
  obtain ⟨A,ha,hf⟩ := projection K H d hd p v' P
  refine ⟨P.image (project A), hne.image _, fun N hN => ?_⟩
  let C (u : {v : H × Finset W // T v.1 v.2}) := hull (g u.val.1) u.val.2
  have hb (y : Pt (Fin d)) (S : Finset (Pt K)) (hS : ∀ x ∈ S, (∃ u, x ∈ C u) ∧ project A x = y) :
      S.card ≤ d := by
    apply hf y
    intro x hx
    obtain ⟨⟨⟨⟨h,s⟩,_⟩,hc⟩,he⟩ := hS x hx
    obtain ⟨w,hw⟩ := flat_hull (p h) (v h) (g h) (hg h) s hc
    refine ⟨⟨h,fun i => w (e.symm i), hw.trans ?_⟩,he⟩
    funext k
    unfold flat
    congr 1
    exact Fintype.sum_equiv e _ _ (by intro i; simp [v'])
  have hit (u : {v : H × Finset W // T v.1 v.2}) : Hits N (project A '' C u) := by
    apply hN _ (image_convex A _ (hull_convex _ _))
    rw [card_image_of_injOn ha]
    obtain ⟨⟨h,s⟩,hs⟩ := u
    apply (ht h s hs).trans
    apply mul_le_mul_of_nonneg_left _ hr
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun w => project A (g h w))
    · intro w hw
      exact mem_filter.mpr ⟨mem_image_of_mem _ (hin h s hs w hw),
        ⟨g h w,hull_mem hw,rfl⟩⟩
    · exact fun i hi j hj he => hinj h (ha (hin h s hs i hi) (hin h s hs j hj) he)
  obtain ⟨M,hm,hh⟩ := transfer _ _ _ C (project A) d hb N hit
  have le := cost M (fun h S hs => hh ⟨(h,S),hs⟩)
  have lp : (0:ℝ) < d := by exact_mod_cast hd
  exact le_of_mul_le_mul_left (le.trans (by exact_mod_cast hm)) lp
end
end Nets
