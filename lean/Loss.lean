import Rounding

namespace Nets
noncomputable section

/-- The centred integer sum from -k to k, with each endpoint once. -/
def symSum : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => symSum k f + f (k+1) + f (-(k+1))

def width (k : ℕ) : ℝ := 2*(k:ℝ)+1

theorem sym_const (k : ℕ) (c : ℝ) : symSum k (fun _ => c) = width k * c := by
  induction k with
  | zero => simp [symSum,width]
  | succ k ih => rw [symSum,ih]; simp only [width,Nat.cast_add,Nat.cast_one]; ring

theorem sym_add (k : ℕ) (f g : ℝ → ℝ) :
    symSum k (fun i => f i + g i) = symSum k f + symSum k g := by
  induction k with
  | zero => simp [symSum]
  | succ k ih => simp only [symSum,ih]; ring

theorem sym_scale (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    symSum k (fun i => c*f i) = c * symSum k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [symSum,ih]; ring

theorem sym_comm (k n : ℕ) (f : ℝ → ℝ → ℝ) :
    symSum k (fun i => symSum n (f i)) = symSum n (fun j => symSum k (fun i => f i j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [symSum]
    rw [ih,sym_add,sym_add]

theorem sym_neg (k : ℕ) (f : ℝ → ℝ) :
    symSum k (fun i => f (-i)) = symSum k f := by
  induction k with
  | zero => simp [symSum]
  | succ k ih => simp only [symSum,ih,neg_neg]; ring

theorem sym_mono {f g : ℝ → ℝ} (k : ℕ)
    (h : ∀ x : ℝ, |x| ≤ k → f x ≤ g x) : symSum k f ≤ symSum k g := by
  induction k with
  | zero => simpa [symSum] using h 0 (by simp)
  | succ k ih =>
    rw [symSum,symSum]
    push_cast at h
    have ha : |(k:ℝ)+1| ≤ (k:ℝ)+1 := (abs_of_nonneg (by positivity)).le
    exact add_le_add (add_le_add (ih (fun x hx => h x (by linarith))) (h _ ha))
      (h _ (by rw [abs_neg]; exact ha))

theorem sym_sq (k : ℕ) : symSum k (fun x => x^2) = width k * (width k ^ 2-1)/12 := by
  induction k with
  | zero => norm_num [symSum,width]
  | succ k ih => rw [symSum,ih]; simp only [width,Nat.cast_add,Nat.cast_one]; ring

theorem pair_abs (a t : ℝ) (ha : 0 ≤ a) :
    |a+t| + |-a+t| = 2*max a |t| := by
  rcases le_total t 0 with ht|ht
  · rw [abs_of_nonpos ht,abs_of_nonpos (show -a+t ≤ 0 by linarith)]
    rcases le_total a (-t) with h|h
    · rw [max_eq_right h,abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h,abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonneg ht,abs_of_nonneg (show 0 ≤ a+t by linarith)]
    rcases le_total a t with h|h
    · rw [max_eq_right h,abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left h,abs_of_nonpos (by linarith)]; ring

/-- One row. Split according to whether the affine function changes sign. -/
theorem one_row (k : ℕ) (a t : ℝ) (ha : 0 < a) :
    4*a*symSum k (fun x => |a*x+t|) ≤ a^2 * width k ^ 2 + 4*t^2 := by
  induction k with
  | zero =>
    simp only [symSum,width,Nat.cast_zero,mul_zero,zero_add]
    nlinarith [sq_nonneg (a-2*|t|),sq_abs t]
  | succ k ih =>
    let z := (k:ℝ)+1
    rcases le_total |t| (a*z) with he|he
    · rw [symSum, add_assoc,mul_neg,pair_abs _ _ (by positivity),max_eq_left he]
      unfold width at *
      push_cast
      nlinarith
    have le : symSum (k+1) (fun x => |a*x+t|) ≤ width (k+1) * |t| := by
      let f := fun x => |a*x+t|
      have hs : symSum (k+1) (fun x => f x + f (-x)) ≤ symSum (k+1) (fun _ => 2*|t|) := by
        apply sym_mono
        intro x hx
        have hx' : |a*x| ≤ |t| := by
          rw [abs_mul,abs_of_pos ha]
          push_cast at hx
          exact (mul_le_mul_of_nonneg_left hx ha.le).trans he
        unfold f
        rw [mul_neg]
        rcases le_total 0 (a*x) with h|h
        · rw [abs_of_nonneg h] at hx'
          rw [pair_abs _ _ h,max_eq_right hx']
        · rw [abs_of_nonpos h] at hx'
          rw [add_comm]
          have p := pair_abs (-(a*x)) t (by linarith)
          rw [max_eq_right hx',neg_neg] at p
          exact p.le
      rw [sym_add,sym_neg,sym_const] at hs
      change symSum (k+1) f ≤ _
      linarith
    nlinarith [mul_le_mul_of_nonneg_left le (show 0 ≤ 4*a by positivity),
      sq_nonneg (a*width (k+1)-2*|t|),sq_abs t]


def block (k : ℕ) (a b : ℝ) :=
  symSum k (fun y => symSum k (fun x => |a*x+b*y|))

theorem block_bound (k : ℕ) (a b : ℝ) (ha : 0 < a) :
    12*a*block k a b ≤ 3*a^2 * width k ^ 3 + width k * (width k ^ 2-1)*b^2 := by
  have h : symSum k (fun y => 4*a*symSum k (fun x => |a*x+b*y|)) ≤
      symSum k (fun y => a^2 * width k ^ 2 + (4*b^2)*y^2) := by
    apply sym_mono
    intro y _
    nlinarith [one_row k a (b*y) ha]
  rw [sym_scale,sym_add,sym_const,sym_scale,sym_sq] at h
  unfold block
  linarith

theorem block_flip (k : ℕ) (a b : ℝ) : block k (-a) b = block k a b := by
  unfold block
  congr 1
  funext y
  simpa only [mul_neg,neg_mul] using sym_neg k (fun x => |a*x+b*y|)

theorem block_swap (k : ℕ) (a b : ℝ) : block k b a = block k a b := by
  unfold block
  rw [sym_comm k k (fun y x => |b*x+a*y|)]
  simp only [add_comm]

def boundary (k n : ℕ) (a : ℝ) := symSum n (block k a)
def total_loss (k n : ℕ) := symSum n (boundary k n)

theorem layer (k n : ℕ) :
    total_loss k (n+1) = total_loss k n +
      2*(boundary k n (n+1) + boundary k (n+1) (n+1)) := by
  have ev (a : ℝ) : boundary k (n+1) (-a) = boundary k (n+1) a := by
    unfold boundary
    simp only [show block k (-a) = block k a by funext x; exact block_flip _ _ _]
  have eq (a : ℝ) : boundary k (n+1) a =
      boundary k n a + block k (n+1) a + block k (n+1) a := by
    rw [boundary,symSum,block_swap k (n+1) a,block_swap k (-((n:ℝ)+1)) a,block_flip]
    rfl
  rw [total_loss,symSum,ev]
  have e := funext eq
  rw [e,sym_add,sym_add]
  unfold total_loss boundary
  ring

theorem boundary_bound (k n : ℕ) (a : ℝ) (ha : 0 < a) :
    12*a*boundary k n a ≤ width n * (3*a^2 * width k ^ 3) +
      width k * (width k ^ 2-1) * (width n * (width n ^ 2-1)/12) := by
  have h : symSum n (fun b => 12*a*block k a b) ≤ symSum n
      (fun b => 3*a^2 * width k ^ 3 + width k * (width k ^ 2-1)*b^2) :=
    sym_mono _ fun b _ => block_bound k a b ha
  rw [sym_scale,sym_add,sym_const,sym_scale,sym_sq] at h
  exact h


theorem total_bound (k n : ℕ) :
    108 * total_loss k n ≤ width k * (40*width k^2-4)*n*(n+1)*width n +
      12*width k*(width k^2-1)*n := by
  induction n with
  | zero =>
    have h (k : ℕ) : symSum k (fun _ => (0:ℝ)) = 0 := by rw [sym_const,mul_zero]
    simp [total_loss,boundary,block,symSum,h]
  | succ n ih =>
    let a := (n:ℝ)+1
    have ha : 0 < a := by unfold a; positivity
    have lo := boundary_bound k n a ha
    have hi := boundary_bound k (n+1) a ha
    have aux :
        108 * (2 * (boundary k n a + boundary k (n+1) a)) ≤
          6*width k*(40*width k^2-4)*a^2 + 12*width k*(width k^2-1) := by
      apply le_of_mul_le_mul_left _ ha
      unfold width a at *
      push_cast at *
      linarith
    rw [layer]
    unfold width a at *
    push_cast at *
    linarith

/-- Entire four-variable average, by exact sums on the integer square. -/
theorem mean_loss (k : ℕ) : total_loss k k ≤ 5/54 * (width k ^ 2)^3 := by
  have h := total_bound k k
  have he : 10 * (width k ^ 2)^3 -
      (width k * (40*width k^2-4)*k*(k+1)*width k + 12*width k*(width k^2-1)*k) =
       80*(k:ℝ)^4 + 208*(k:ℝ)^3 + 212*(k:ℝ)^2 + 84*(k:ℝ) + 10 := by
    unfold width
    ring
  have hp : 0 ≤ 80*(k:ℝ)^4 + 208*(k:ℝ)^3 + 212*(k:ℝ)^2 + 84*(k:ℝ) + 10 := by positivity
  linarith

end
end Nets
