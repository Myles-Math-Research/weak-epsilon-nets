import Applications
namespace Nets
open Finset
noncomputable section
open scoped Classical

variable {X I : Type}

theorem sum_mono_R {J : Type} (s : Finset J) (f g : J → ℝ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact add_le_add (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem greedy_point (C : I → Set X) (P : Finset X) (hne : P.Nonempty) (w : X → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (b : ℕ) (hs : ∑ x ∈ P, w x ≤ (b:ℝ))
    (A : Finset I) (hc : ∀ i ∈ A, 1 ≤ weight P w (C i)) :
    ∃ x ∈ P, A.card ≤ b * (A.filter (fun i => x ∈ C i)).card := by
  let count := fun x => (A.filter (fun i => x ∈ C i)).card
  obtain ⟨x,hx,hm⟩ := P.exists_max_image count hne
  refine ⟨x,hx,?_⟩
  have le : (A.card:ℝ) ≤ b * (count x:ℝ) := by
    calc
      (A.card:ℝ) = ∑ _i ∈ A, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ A, weight P w (C i) := sum_mono_R _ _ _ hc
      _ = ∑ y ∈ P, w y * (count y:ℝ) := by
        unfold weight count
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by rw [← sum_filter]; simp [mul_comm]
      _ ≤ ∑ y ∈ P, w y * (count x:ℝ) :=
        sum_mono_R _ _ _ (fun y hy => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm y hy)) (hw y hy))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs (by positivity)
  exact_mod_cast le

/-- In b steps, cover at least half. Only uncovered sets incur more cost. -/
theorem round_half (C : I → Set X) (P : Finset X) (hne : P.Nonempty) (w : X → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (b : ℕ) (hb : 0 < b) (hs : ∑ x ∈ P, w x ≤ (b:ℝ))
    (A : Finset I) (hc : ∀ i ∈ A, 1 ≤ weight P w (C i)) :
    ∃ N : Finset X, N.card ≤ b ∧
      ∃ B ⊆ A, 2*B.card ≤ A.card ∧ ∀ i ∈ A, i ∉ B → Hits N (C i) := by
  have aux (j : ℕ) : ∃ N : Finset X, N.card ≤ j ∧ ∃ B ⊆ A,
      (2*B.card ≤ A.card ∨ 2*b*B.card + j*A.card ≤ 2*b*A.card) ∧
      ∀ i ∈ A, i ∉ B → Hits N (C i) := by
    induction j with
    | zero => exact ⟨∅,by simp,A,subset_refl _,Or.inr (by simp),fun i h h' => False.elim (h' h)⟩
    | succ j ih =>
      obtain ⟨N,hn,B,hB,he,hh⟩ := ih
      by_cases hl : 2*B.card ≤ A.card
      · exact ⟨N,by omega,B,hB,Or.inl hl,hh⟩
      have he' := he.resolve_left hl
      obtain ⟨x,_,hx⟩ := greedy_point C P hne w hw b hs B (fun i hi => hc _ (hB hi))
      let D := B.filter (fun i => x ∈ C i)
      have eq := card_sdiff_add_card_eq_card (show D ⊆ B from filter_subset _ _)
      refine ⟨insert x N,(card_insert_le _ _).trans (by omega),B \ D,Subset.trans sdiff_subset hB,
        Or.inr ?_,?_⟩
      · change B.card ≤ b * D.card at hx
        nlinarith [congrArg (fun n : ℕ => 2*b*n) eq]
      · intro i hi he
        by_cases hi' : i ∈ B
        · exact ⟨x,mem_insert_self _ _,(mem_filter.mp
            (show i ∈ D by by_contra h; exact he (mem_sdiff.mpr ⟨hi',h⟩))).2⟩
        · obtain ⟨y,hy,hy'⟩ := hh i hi hi'
          exact ⟨y,mem_insert_of_mem hy,hy'⟩
  obtain ⟨N,hn,B,hB,he,hh⟩ := aux b
  refine ⟨N,hn,B,hB,?_,hh⟩
  rcases he with he|he
  · exact he
  · apply Nat.le_of_mul_le_mul_left _ hb
    nlinarith

theorem rounding (C : I → Set X) (P : Finset X) (hne : P.Nonempty) (w : X → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (b : ℕ) (hb : 0 < b) (hs : ∑ x ∈ P, w x ≤ (b:ℝ))
    (k : ℕ) (A : Finset I) (hc : ∀ i ∈ A, 1 ≤ weight P w (C i)) (ha : A.card ≤ 2^k*b) :
    ∃ N : Finset X, N.card ≤ (k+1)*b ∧ ∀ i ∈ A, Hits N (C i) := by
  induction k generalizing A with
  | zero =>
    have h (i : A) : ∃ x, x ∈ C i := by
      by_contra! he
      have h' := hc i i.property
      simp [weight,he] at h'
      norm_num at h'
    choose f hf using h
    refine ⟨univ.image f,card_image_le.trans ?_, fun i hi =>
      ⟨f ⟨i,hi⟩,mem_image_of_mem _ (mem_univ _),hf ⟨i,hi⟩⟩⟩
    simpa using ha
  | succ k ih =>
    obtain ⟨N,hn,B,hB,he,hh⟩ := round_half C P hne w hw b hb hs A hc
    rw [pow_succ, mul_comm (2^k),mul_assoc] at ha
    obtain ⟨M,hm,h⟩ := ih B (fun i hi => hc _ (hB hi)) (by omega)
    refine ⟨N ∪ M,(card_union_le _ _).trans ?_,fun i hi => ?_⟩
    · rw [Nat.succ_mul]; omega
    · by_cases e : i ∈ B
      · obtain ⟨x,hx,hx'⟩ := h _ e
        exact ⟨x, mem_union_right _ hx,hx'⟩
      · obtain ⟨x,hx,hx'⟩ := hh _ hi e
        exact ⟨x, mem_union_left _ hx,hx'⟩

/-- Resource ledger for disjoint copies of the basic finite example. -/
theorem copies (a v u R : ℕ) (ha : 0 < a) (hv : 0 < v) (fit : 2*a*v ≤ R) :
    ∃ k : ℕ, k*(2*a*v) ≤ R ∧ k*(a*v*u) ≤ R*u ∧
      k*(v*u*2^u) ≤ R*4^u ∧ R*u ≤ 4*a*(k*(v*u)) := by
  let b := 2*a*v
  have hb : 0 < b := by unfold b; positivity
  let k := R/b
  have hk : 0 < k := Nat.div_pos fit hb
  have lo : k*b ≤ R := Nat.div_mul_le_self _ _
  have hi : R ≤ 2*(k*b) := calc
    R ≤ b*(k+1) := (Nat.lt_mul_div_succ R hb).le
    _ ≤ b*(k+k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have kv : k*v ≤ R :=
    le_trans (Nat.mul_le_mul_left k (show v ≤ b by unfold b; nlinarith)) lo
  refine ⟨k,lo,?_,?_,?_⟩
  · have e := Nat.mul_le_mul_right u lo
    unfold b at e
    nlinarith
  · calc
      k*(v*u*2^u) = k*v*(u*2^u) := by ring
      _ ≤ R*(2^u*2^u) := Nat.mul_le_mul kv (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = R*4^u := by rw [← mul_pow]; rfl
  · have e := Nat.mul_le_mul_right u hi
    unfold b at e
    nlinarith

end
end Nets
