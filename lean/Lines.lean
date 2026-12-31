import Charge

namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {q : ℕ}

def path2 (h : Label 2 q) (u v : ℝ) : Pt (Row 2)
  | none => 1
  | some none => h.2.val + (h.1 0).val*u + (h.1 1).val*v
  | some (some i) => if i = 0 then u else v

theorem eval2 (h : Label 2 q) (x : Box 2 q) :
    (ht h x : ℝ) = h.2.val + (h.1 0).val*((x 0).val:ℝ) + (h.1 1).val*((x 1).val:ℝ) := by
  simp [ht,show (univ : Finset (Fin 2)) = {0,1} by decide,add_assoc]

theorem params2 (h : Label 2 q) (x : Box 2 q) :
    grid x (ht h x) = path2 h (x 0).val (x 1).val := by
  funext j
  rcases j with _|(_|j)
  · rfl
  · exact eval2 h x
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [grid,path2]

theorem affine_path (h : Label 2 q) (p u r v : ℝ) :
    ∃ a b : Pt (Row 2), ∀ t, path2 h (p + t*u) (r + t*v) = fun j => a j + t * b j := by
  refine ⟨path2 h p r,fun j => path2 h (p+u) (r+v) j - path2 h p r j,fun t => ?_⟩
  funext j
  rcases j with _|(_|j)
  · simp [path2]
  · simp only [path2]; ring
  · by_cases e : j = 0 <;> simp only [path2,e,if_false,if_true] <;> ring

theorem line (h g : Label 2 q) (hne : h ≠ g) :
    ∃ a b : Pt (Row 2), ∀ x, ht h x = ht g x →
      ∃ t : ℝ, grid x (ht h x) = fun j => a j + t * b j := by
  let A : ℝ := (h.1 0).val - ((g.1 0).val:ℝ)
  let B : ℝ := (h.1 1).val - ((g.1 1).val:ℝ)
  let C : ℝ := g.2.val - (h.2.val:ℝ)
  have eq (x : Box 2 q) (hx : ht h x = ht g x) :
      A * (x 0).val + B * (x 1).val = C := by
    unfold A B C
    linarith [eval2 h x,eval2 g x,congrArg (fun n : ℕ => (n:ℝ)) hx]
  by_cases ha : A = 0
  · by_cases hb : B = 0
    · refine ⟨fun _ => 0,fun _ => 0,fun x hx => ?_⟩
      exfalso
      apply hne
      have hc := eq x hx
      rw [ha,hb,zero_mul,zero_mul,zero_add] at hc
      apply Prod.ext
      · funext i
        apply Fin.ext
        rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
        · exact_mod_cast sub_eq_zero.mp ha
        · exact_mod_cast sub_eq_zero.mp hb
      · apply Fin.ext
        exact_mod_cast (sub_eq_zero.mp hc.symm).symm
    obtain ⟨a,b,he⟩ := affine_path h 0 1 (C/B) 0
    refine ⟨a,b,fun x hx => ⟨(x 0).val,?_⟩⟩
    rw [params2,← he]
    have hx' := eq x hx
    have hy : ((x 1).val:ℝ) = C/B := (eq_div_iff hb).mpr (by rw [ha] at hx'; linarith)
    simp [hy]
  obtain ⟨a,b,he⟩ := affine_path h (C/A) (-B/A) 0 1
  refine ⟨a,b,fun x hx => ⟨(x 1).val,?_⟩⟩
  rw [params2,← he]
  have hy : ((x 0).val:ℝ) = C/A + (x 1).val * (-B/A) := by
    field_simp
    linarith [eq x hx]
  simp [hy]

theorem shared_flat (h g : Label 2 q) (hne : h ≠ g) :
    ∃ (p : Source) (v : Fin 5 → Source) (T : Finset (Fin 5)),
      T.card ≤ 2 ∧ (∀ i ∉ T, ∀ k, v i k = 0) ∧
      ∀ x, ht h x = ht g x → ∃ w, vertex h x = flat p v w := by
  obtain ⟨a,b,he⟩ := line h g hne
  let v (i : Fin 5) (k : Coords 2) :=
    if i = 0 then a k.1 * b k.2 + b k.1 * a k.2 else if i = 1 then b k.1*b k.2 else 0
  refine ⟨moment a,v,{0,1},by decide, ?_,fun x hx => ?_⟩
  · intro i hi k
    simp at hi
    simp [v,hi.1,hi.2]
  obtain ⟨t,ht⟩ := he x hx
  refine ⟨fun i => if i = 0 then t else t^2,?_⟩
  funext k
  simp [vertex,ht,flat,moment,v,show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  ring


theorem two_charts (h g : Label 2 q) :
    ∃ (p : Source) (v : Fin 5 → Source) (T : Finset (Fin 5)),
      T.card + (if h = g then 1 else 3) ≤ 6 ∧ (∀ i ∉ T, ∀ k, v i k = 0) ∧
      ∀ x, ht h x = ht g x → ∃ w, vertex h x = flat p v w := by
  by_cases e : h = g
  · let f : Vars 2 ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [vars_card]; decide)
    let v := chartV (offset h) (direction h)
    refine ⟨chartP (offset h),fun i => v (f.symm i),univ,by simp [e],by simp,fun x _ => ?_⟩
    obtain ⟨u,hu⟩ := vertex_chart h x
    refine ⟨fun i => u (f.symm i),?_⟩
    rw [hu]
    funext k
    unfold flat
    congr 1
    exact Fintype.sum_equiv f _ _ (by intro i; simp [v])
  obtain ⟨p,v,T,ht,hv,he⟩ := shared_flat h g e
  exact ⟨p,v,T,by rw [if_neg e]; omega,hv,he⟩

/-- Intersect a moment hull with the zero face of another quadratic test. -/
theorem zero_face (h g : Label 2 q) (S : Finset (Box 2 q)) {X : Source}
    (hx : X ∈ hull (vertex h) S) (hg : g ∈ labels X) :
    X ∈ hull (vertex h) (S.filter (fun x => ht h x = ht g x)) := by
  let F := hull (vertex h) (S.filter (fun x => ht h x = ht g x))
  let f := score (normal g)
  let C : Set Source := {Y | 0 ≤ f Y ∧ (f Y = 0 → Y ∈ F)}
  have co : convexR C := by
    rintro Y ⟨hy,hy'⟩ Z ⟨hz,hz'⟩ t ht ht'
    have hu := sub_nonneg.mpr ht'
    constructor
    · unfold f; rw [mix]
      exact add_nonneg (mul_nonneg ht hy) (mul_nonneg hu hz)
    intro e
    unfold f at e
    rw [mix] at e
    have h1 := (add_eq_zero_iff_of_nonneg (mul_nonneg ht hy) (mul_nonneg hu hz)).mp e
    rcases (mul_eq_zero.mp h1.1) with h0|h0
    · subst t
      simp at h1
      simpa using hz' h1
    rcases (mul_eq_zero.mp h1.2) with h2|h2
    · have : t = 1 := by linarith
      simpa [this] using hy' h0
    exact hull_convex _ _ _ (hy' h0) _ (hz' h2) t ht ht'
  have gen (x) (hxs : x ∈ S) : vertex h x ∈ C := by
    have e : f (vertex h x) = dot (normal g) (grid x (ht h x)) ^ 2 := square _ _
    refine ⟨e.symm ▸ sq_nonneg _, fun he => hull_mem (mem_filter.mpr ⟨hxs,?_⟩)⟩
    exact ((test g _ _).mp (eq_zero_of_pow_eq_zero (e.symm.trans he))).symm
  exact (hx C co gen).2 (mem_filter.mp hg).2

theorem available (G : Finset (Label 2 q)) (P : Finset Source) :
    ∃ A : Fin 6 → Coords 2 → ℕ, Set.InjOn (project A) ↑P ∧
      ∀ (y : Pt (Fin 6)) (M : Finset Source),
        (∀ X ∈ M, project A X = y ∧ ∃ h ∈ G, ∃ S, X ∈ hull (vertex h) S) →
        ∑ X ∈ M, units G X ≤ 6 := by
  choose p v T hc hv he using fun a : Label 2 q × Label 2 q => two_charts a.1 a.2
  obtain ⟨A,ha,hf⟩ := weighted_projection 6 (by decide) (by simp) p v T hv P
  refine ⟨A,ha,fun y M hm => hf y M _ ?_⟩
  intro X hX
  obtain ⟨hy,h,hh,S,hs⟩ := hm X hX
  obtain ⟨hl,_⟩ := replace_point h S hs
  have exists_g : ∃ g ∈ labels X, units G X ≤ if h = g then 1 else 3 := by
    unfold units
    split
    · exact ⟨h,hl,by simp⟩
    · rename_i hn
      by_contra! hne
      apply hn
      have sub : served G X ⊆ {h} := by
        intro g hg
        have e := hne g (mem_inter.mp hg).2
        by_cases hgh : h = g
        · simp [hgh]
        · simp [hgh] at e
      exact (card_le_card sub).trans (by simp)
  obtain ⟨g,hg,hc'⟩ := exists_g
  refine ⟨hy,(h,g),?_⟩
  have m := zero_face h g S hs hg
  let f := S.filter (fun x => ht h x = ht g x)
  have hf' : ∀ x ∈ f, ∃ w, vertex h x = flat (p (h,g)) (v (h,g)) w :=
    fun x hx => he (h,g) x (mem_filter.mp hx).2
  have e : ∃ w, X = flat (p (h,g)) (v (h,g)) w := by
    refine m {Y | ∃ w, Y = flat (p (h,g)) (v (h,g)) w} ?_ hf'
    rintro _ ⟨u,rfl⟩ _ ⟨w,rfl⟩ t _ _
    refine ⟨fun b => t * u b + (1-t)*w b, ?_⟩
    funext k
    simp only [flat,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring
  obtain ⟨u,hu⟩ := e
  have hc'' := hc (h,g)
  dsimp only at hc''
  exact ⟨u,hu,by omega⟩

end
end Nets
