import Support
namespace Nets
open Finset
noncomputable section
open scoped Classical
variable {s q : ℕ}

theorem orthogonal {L : Finset (Label s q)} {a b} (ha : a ∈ L) (hb : b ∈ L)
    {x u} (hx : x ∈ common L) (hu : u ∈ common L) :
    ∑ i, (((a.1 i).val : ℝ) - (b.1 i).val) * ((x i).val - ((u i).val : ℝ)) = 0 := by
  have e (z) (h : z ∈ common L) :
      (a.2.val:ℝ) + ∑ i, ((a.1 i).val:ℝ) * (z i).val =
      (b.2.val:ℝ) + ∑ i, ((b.1 i).val:ℝ) * (z i).val := by
    exact_mod_cast (mem_filter.mp h).2 a ha b hb
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  linarith [e x hx, e u hu]

def separates (X : Finset (Box s q)) (J : Finset (Fin s)) :=
  ∀ x ∈ X, ∀ u ∈ X, (∀ i ∈ J, x i = u i) → x = u

/-- An irredundant set of coordinates for the common points leaves
    complementary coordinates that distinguish the slopes. -/
theorem local_code (L : Finset (Label s q)) (X W : Finset (Box s q))
    (hsupport : X ⊆ common L)
    (closed : ∀ a ∈ L, ∀ x ∈ X, ∀ J : Finset (Fin s),
      (fun i => if i ∈ J then x i else a.1 i) ∈ W) :
    (L ×ˢ X).card ≤ W.card := by
  let U := univ.powerset.filter (separates X)
  have hu : univ ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),
    fun x _ u _ h => funext (fun i => h i (mem_univ _))⟩
  obtain ⟨J,hJ,mJ⟩ := U.exists_min_image card ⟨_,hu⟩
  have hs := (mem_filter.mp hJ).2
  let enc := fun p : Label s q × Box s q => fun i => if i ∈ J then p.2 i else p.1.1 i
  have hin : Set.InjOn enc ↑(L ×ˢ X) := by
    rintro ⟨a,x⟩ hp ⟨b,y⟩ hp' he
    obtain ⟨ha,hx⟩ := mem_product.mp hp
    obtain ⟨hb,hy⟩ := mem_product.mp hp'
    have e0 := hs x hx y hy (fun i hi => by simpa [enc,hi] using congrFun he i)
    subst y
    have e1 (i) (hi : i ∉ J) : a.1 i = b.1 i := by simpa [enc,hi] using congrFun he i
    have e2 : a.1 = b.1 := by
      funext i
      by_contra hne
      have hi : i ∈ J := by by_contra h; exact hne (e1 i h)
      have small : separates X (J.erase i) := by
        intro z hz u hu' hg
        apply hs z hz u hu'
        intro k hk
        by_cases hki : k = i
        · subst k
          have eo := orthogonal ha hb (hsupport hz) (hsupport hu')
          rw [sum_eq_single i] at eo
          · have hn : ((a.1 i).val : ℝ) - (b.1 i).val ≠ 0 :=
              sub_ne_zero.mpr (by exact_mod_cast (show (a.1 i).val ≠ (b.1 i).val from
                fun e => hne (Fin.ext e)))
            apply Fin.ext
            exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp eo).resolve_left hn)
          · intro j _ hji
            by_cases hj : j ∈ J
            · rw [hg j (mem_erase.mpr ⟨hji,hj⟩)]; simp
            · rw [e1 j hj]; simp
          · simp
        · exact hg k (mem_erase.mpr ⟨hki,hk⟩)
      have ge := mJ (J.erase i) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),small⟩)
      exact ge.not_gt (card_erase_lt_of_mem hi)
    have e3 := (mem_filter.mp (hsupport hx)).2 a ha b hb
    unfold ht at e3
    rw [e2] at e3
    exact Prod.ext (Prod.ext e2 (Fin.ext (Nat.add_right_cancel e3))) rfl
  apply card_le_card_of_injOn enc _ hin
  intro p hp
  exact closed _ (mem_product.mp hp).1 _ (mem_product.mp hp).2 J

theorem code_bound (L : Finset (Label s q)) : (L ×ˢ common L).card ≤ q^s := by
  have he := local_code L (common L) univ (subset_refl _) (by intros; exact mem_univ _)
  simpa only [card_univ,Box,Fintype.card_fun,Fintype.card_fin] using he

def marks (s q : ℕ) (X : Pt (Coords s)) : Finset (Label s q × Box s q) :=
  labels X ×ˢ common (labels X)

theorem tally (M : Finset (Pt (Coords s)))
    (hit : ∀ h : Label s q, ∀ S : Finset (Box s q), q^s ≤ 2*S.card → Hits M (hull (vertex h) S))
    (hq : 0 < q) : q^(s+2) ≤ 2*M.card := by
  let U := M.biUnion (marks s q)
  have upper : U.card ≤ M.card * q^s := by
    refine card_biUnion_le.trans ((sum_bound M _ (fun _ => q^s)
      (fun X _ => code_bound (labels X))).trans ?_)
    simp
  let T (h : Label s q) := univ.filter (fun x : Box s q => (h,x) ∈ U)
  have each (h : Label s q) : q^s ≤ 2*(T h).card := by
    by_contra! hf
    have e := card_sdiff_add_card_eq_card (subset_univ (T h))
    simp only [card_univ,Box,Fintype.card_fun,Fintype.card_fin] at e
    obtain ⟨X,hM,hX⟩ := hit h (univ \ T h) (by omega)
    obtain ⟨hl,x,hx,hc⟩ := replace_point h _ hX
    apply (mem_sdiff.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨X,hM,mem_product.mpr ⟨hl,hc⟩⟩⟩
  have totals : (∑ h, (T h).card) = U.card := by
    have hz (h : Label s q) : (T h).card = ∑ x, if (h,x) ∈ U then 1 else (0:ℕ) := by
      simp [sum_boole,T]
    simp_rw [hz]
    rw [← Fintype.sum_prod_type (fun z : Label s q × Box s q => if z ∈ U then 1 else (0:ℕ))]
    simp
  have le := sum_bound univ _ _ (fun h _ => each h)
  rw [← mul_sum,totals,sum_const,card_univ,smul_eq_mul] at le
  simp only [Label,Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq s)
  calc
    q^(s+2)*q^s = (q^s*q^2)*q^s := by rw [pow_add]
    _ ≤ 2 * U.card := le
    _ ≤ 2*(M.card*q^s) := Nat.mul_le_mul_left 2 upper
    _ = _ := by ring
end
end Nets
