import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1
import Mathlib
import Mathlib

namespace LitCyclic
private theorem projRange {N a : ℕ} (hN : 0 < N) (ha : a < 2*N) :
    (if a < N then a+1 else a+1-N) ∈ Finset.Icc 1 N := by
  simp only [Finset.mem_Icc]; split <;> omega

private theorem signedStep {N a b s : ℕ} (ha : a < 2*N) (hb : b < 2*N) (hs : s < 2*N)
    (h : a < N ↔ b < N) (h' : b = a+s ∨ b+2*N = a+s) :
    let F := fun (z : ℕ) => if z < N then z+1 else z+1-N
    (s ≤ N → F b = F a + s) ∧ (N < s → F b + (2*N-s) = F a) := by
  dsimp only
  by_cases A : a < N
  · have B := h.mp A
    simp only [if_pos A, if_pos B]; rcases h' with h'|h' <;> constructor <;> intro hs' <;> omega
  · have B := mt h.mpr A
    simp only [if_neg A, if_neg B]; rcases h' with h'|h' <;> constructor <;> intro hs' <;> omega

private lemma ascend {x : ℕ → ℕ} {s k : ℕ} (h : ∀ j, j+1 < k → x (j+1) = x j + s) : ∀ j, j < k → x j = x 0 + j*s := by
  intro j; induction j with
  | zero => simp
  | succ j ih => intro hj; rw [h j hj, ih (by omega), Nat.succ_mul]; omega

private lemma descend {x : ℕ → ℕ} {s k : ℕ} (h : ∀ j, j+1 < k → x (j+1) + s = x j) : ∀ j, j < k → x (k-1-j) = x (k-1) + j*s := by
  intro j; induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have A := h (k-1-(j+1)) (by omega)
    rw [show k-1-(j+1)+1=k-1-j by omega] at A
    have B := ih (by omega)
    rw [Nat.succ_mul]; omega

private theorem wrap {N a s : ℕ} (ha : a < 2*N) (hs : s < 2*N) :
    (a+s)%(2*N) = a+s ∨ (a+s)%(2*N)+2*N = a+s := by
  by_cases h : a+s < 2*N
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : 2*N ≤ a+s), Nat.mod_eq_of_lt (show a+s-2*N < 2*N by omega)]
    omega

theorem liftColor (N : ℕ) (hN : 0 < N) (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ Finset.Icc 1 N, f x ∈ T) :
    ∃ (U : Finset ℕ) (g : ℕ → ℕ), U.card ≤ 2*T.card ∧
      (∀ x < 2*N, g x ∈ U) ∧ ∀ k b s : ℕ, 2 ≤ k → 0 < s → s < 2*N →
      (∀ j < k, g ((b+j*s)%(2*N)) = g (b%(2*N))) →
      ∃ a d c : ℕ, 0 < d ∧ ∀ j < k, a+j*d ∈ Finset.Icc 1 N ∧ f (a+j*d) = c := by
  classical
  let proj (a : ℕ) := if a < N then a+1 else a+1-N
  let g (a : ℕ) := 2 * f (proj a) + (if a < N then 0 else 1)
  let L := T.image (fun t => 2*t)
  let R := T.image (fun t => 2*t+1)
  refine ⟨L ∪ R,g,?_,?_,?_⟩
  · have h := Finset.card_union_le L R
    have hl : L.card ≤ T.card := Finset.card_image_le
    have hr : R.card ≤ T.card := Finset.card_image_le
    omega
  · intro z hz
    have h := hf (proj z) (projRange hN hz)
    by_cases A : z < N
    · apply Finset.mem_union_left; exact Finset.mem_image.mpr ⟨_,h,by simp [g,A]⟩
    · apply Finset.mem_union_right; exact Finset.mem_image.mpr ⟨_,h,by simp [g,A]⟩
  intro k b s hk hs hsN hrun
  let r (j : ℕ) := (b+j*s)%(2*N)
  have hr (j : ℕ) : r j < 2*N := Nat.mod_lt _ (by omega)
  have data {j : ℕ} (hj : j < k) : (r j < N ↔ r 0 < N) ∧ f (proj (r j)) = f (proj (r 0)) := by
    have H : g (r j) = g (r 0) := by simpa [r] using hrun j hj
    by_cases A : r j < N <;> by_cases B : r 0 < N <;> simp [g,A,B] at H <;> constructor <;> omega
  have step (j : ℕ) (hj : j+1 < k) := by
    have he : r (j+1) = (r j+s)%(2*N) := by
      simp only [r,Nat.add_mul,one_mul,← Nat.add_assoc,Nat.mod_add_mod]
    have hw := wrap (hr j) hsN
    rw [← he] at hw
    exact signedStep (hr j) (hr (j+1)) hsN ((data (j := j) (by omega)).1.trans (data hj).1.symm) hw
  by_cases H : s ≤ N
  · have P := ascend (x := fun j => proj (r j)) (s := s) (k := k) (fun j hj => (step j hj).1 H)
    refine ⟨proj (r 0), s, f (proj (r 0)), hs, ?_⟩
    intro j hj; rw [← P j hj]; exact ⟨projRange hN (hr j), (data hj).2⟩
  · have P := descend (x := fun j => proj (r j)) (s := 2*N-s) (k := k) (fun j hj => (step j hj).2 (by omega))
    refine ⟨proj (r (k-1)), 2*N-s, f (proj (r 0)), by omega, ?_⟩
    intro j hj; rw [← P j hj]; exact ⟨projRange hN (hr _), (data (j := k-1-j) (by omega)).2⟩

end LitCyclic
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1.H2 := by exact LitCyclic.liftColor
