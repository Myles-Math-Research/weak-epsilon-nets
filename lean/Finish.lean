import Loss
namespace Nets
open Finset
noncomputable section

/-- Interface for the centred integer grid. Its last field only counts
    the overlap of two integer intervals for each slope and base point. -/
def GridRealization (k L : ℕ) : Prop :=
  ∃ (q : ℕ) (G : Finset (Label 2 q)) (W : Finset (Box 2 q))
    (D : Label 2 q → Finset (Box 2 q)) (P : Finset Source),
    (∀ h ∈ G, D h ⊆ W) ∧ Mixed G W ∧ P.Nonempty ∧
    (∀ h ∈ G, ∀ x ∈ D h, vertex h x ∈ P) ∧
    (W.card:ℝ) = width k ^ 2 ∧ G.card = W.card*L ∧ P.card ≤ W.card*L ∧
    (W.card:ℝ)^2 * L ≤ ((∑ h ∈ G, (D h).card : ℕ) : ℝ) + total_loss k k

theorem explicit_six
    (realize : ∀ k L : ℕ, 0 < L → GridRealization k L)
    (r : ℝ) (hr : 2 ≤ r) : Hard 6 r (r^2/15-r) := by
  obtain ⟨L,k,hl,hle,hq⟩ := finite_round r hr
  obtain ⟨q,G,W,D,P,hd,closed,hp,hi,hw,hg,hP,hI⟩ := realize k L hl
  have hw' : 0 < W.card := by
    have e : 0 < (W.card:ℝ) := by rw [hw]; unfold width; positivity
    exact_mod_cast e
  have hmean := mean_loss k
  rw [← hw] at hmean
  have inc : (W.card:ℝ)^2 * ((L:ℝ) - (5/54)*W.card) ≤
      ((∑ h ∈ G, (D h).card : ℕ) : ℝ) := by linarith
  obtain ⟨Y,hy,hn⟩ := improved_six G W D hd closed P hp hi r L
    (by positivity) hle hw' (by exact_mod_cast hg) (by exact_mod_cast hP) inc
  rw [hw] at hn
  exact ⟨Y,hy,fun N e => hq.trans (hn N e)⟩
end
end Nets
