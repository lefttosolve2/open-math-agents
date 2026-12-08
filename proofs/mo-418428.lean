import OMAStatements.S_mo_418428
import Mathlib

-- Problem: mo-418428
-- Upstream: https://mathoverflow.net/questions/418428
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux418428
open OMA.S_mo_418428

lemma stats_eq1 (i j : ℕ) : stats [(i,j),(i+2,j)] = stats [(i+1,j),(i+1,j)] := by
  simp only [stats, Stats.mk.injEq]
  refine ⟨trivial, ?_, trivial, ?_⟩ <;> ring

lemma stats_eq2 (i j : ℕ) : stats [(i,j),(i,j+2)] = stats [(i,j+1),(i,j+1)] := by
  simp only [stats, Stats.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> ring

lemma dec_pair (f g : ℕ → ℝ) (x y x' y' : ℕ) :
    decoded f g [(x,y),(x',y')] = f x * g y + f x' * g y' := by
  simp [decoded]

lemma allowed_pair (m n x y x' y' : ℕ) (h1 : x ≤ m) (h2 : y ≤ n) (h3 : x' ≤ m) (h4 : y' ≤ n) :
    allowed m n [(x,y),(x',y')] := by
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩

lemma affine_of_sd (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ i, i+2 ≤ m → f i - 2*f (i+1) + f (i+2) = 0) : affineOn m f := by
  refine ⟨f 1 - f 0, f 0, ?_⟩
  have key : ∀ i : ℕ, i+1 ≤ m → f i = (f 1 - f 0) * (i:ℝ) + f 0 ∧
      f (i+1) = (f 1 - f 0) * ((i:ℝ)+1) + f 0 := by
    intro i
    induction i with
    | zero => intro _; constructor <;> simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := h k (by omega)
      refine ⟨by push_cast; exact h2, ?_⟩
      push_cast
      linarith
  intro i hi
  rcases i with _ | k
  · simp
  · have := (key k hi).2
    push_cast
    exact this

lemma dec_zero_left (m n : ℕ) (f g : ℕ → ℝ) (hf : zeroOn m f) :
    ∀ l, allowed m n l → decoded f g l = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro hl
    obtain ⟨x, y⟩ := p
    have h1 := hl (x,y) (by simp)
    have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [decoded, h2, hf x h1.1]
    simp

lemma dec_zero_right (m n : ℕ) (f g : ℕ → ℝ) (hg : zeroOn n g) :
    ∀ l, allowed m n l → decoded f g l = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro hl
    obtain ⟨x, y⟩ := p
    have h1 := hl (x,y) (by simp)
    have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [decoded, h2, hg y h1.2]
    simp

lemma dec_affine (m n : ℕ) (f g : ℕ → ℝ) (a b c d : ℝ)
    (hf : ∀ i ≤ m, f i = a * i + b) (hg : ∀ i ≤ n, g i = c * i + d) :
    ∀ l, allowed m n l →
      a * c * ((stats l).dot : ℝ) + a * d * ((stats l).leftSum : ℝ)
        + b * c * ((stats l).rightSum : ℝ) + b * d * ((stats l).count : ℝ) = decoded f g l := by
  intro l
  induction l with
  | nil => intro _; simp [stats, decoded]
  | cons p rest ih =>
    intro hl
    obtain ⟨x, y⟩ := p
    have h1 := hl (x,y) (by simp)
    have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [decoded, stats, ← h2, hf x h1.1, hg y h1.2]
    push_cast
    ring

end OMA.Aux418428

open OMA.S_mo_418428 OMA.Aux418428 in
theorem OMA.solution : type_of% @OMA.S_mo_418428.main := by
  intro m n f g
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨post, h⟩
    have k1 : ∀ i j, i+2 ≤ m → j ≤ n → (f i - 2*f (i+1) + f (i+2)) * g j = 0 := by
      intro i j hi hj
      have hA := h _ (allowed_pair m n i j (i+2) j (by omega) hj hi hj)
      have hB := h _ (allowed_pair m n (i+1) j (i+1) j (by omega) hj (by omega) hj)
      rw [stats_eq1, hB, dec_pair, dec_pair] at hA
      linarith
    have k2 : ∀ i j, i ≤ m → j+2 ≤ n → f i * (g j - 2*g (j+1) + g (j+2)) = 0 := by
      intro i j hi hj
      have hA := h _ (allowed_pair m n i j i (j+2) hi (by omega) hi hj)
      have hB := h _ (allowed_pair m n i (j+1) i (j+1) hi (by omega) hi (by omega))
      rw [stats_eq2, hB, dec_pair, dec_pair] at hA
      linarith
    by_cases hf : zeroOn m f
    · exact Or.inl hf
    by_cases hg : zeroOn n g
    · exact Or.inr (Or.inl hg)
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · unfold zeroOn at hg
      push Not at hg
      obtain ⟨j, hj, hj0⟩ := hg
      exact affine_of_sd m f (fun i hi => (mul_eq_zero.mp (k1 i j hi hj)).resolve_right hj0)
    · unfold zeroOn at hf
      push Not at hf
      obtain ⟨i, hi, hi0⟩ := hf
      exact affine_of_sd n g (fun j hj => (mul_eq_zero.mp (k2 i j hi hj)).resolve_left hi0)
  · rintro (hf | hg | ⟨⟨a, b, hf⟩, ⟨c, d, hg⟩⟩)
    · exact ⟨fun _ => 0, fun l hl => (dec_zero_left m n f g hf l hl).symm⟩
    · exact ⟨fun _ => 0, fun l hl => (dec_zero_right m n f g hg l hl).symm⟩
    · exact ⟨fun s => a * c * (s.dot : ℝ) + a * d * (s.leftSum : ℝ)
        + b * c * (s.rightSum : ℝ) + b * d * (s.count : ℝ), dec_affine m n f g a b c d hf hg⟩
  · intro post i j hi hj a b
    have e : stats a = stats b := stats_eq1 i j
    refine ⟨e, ?_⟩
    rw [e]
    have da : decoded f g a = f i * g j + f (i+2) * g j := dec_pair ..
    have db : decoded f g b = f (i+1) * g j + f (i+1) * g j := dec_pair ..
    rw [da, db]
    generalize post (stats b) = p
    have hx : (f i - 2*f (i+1) + f (i+2)) * g j =
        (p - (f (i+1) * g j + f (i+1) * g j)) - (p - (f i * g j + f (i+2) * g j)) := by ring
    rw [hx]
    have t := abs_sub (p - (f (i+1) * g j + f (i+1) * g j)) (p - (f i * g j + f (i+2) * g j))
    have l1 := le_max_left |p - (f i * g j + f (i+2) * g j)| |p - (f (i+1) * g j + f (i+1) * g j)|
    have l2 := le_max_right |p - (f i * g j + f (i+2) * g j)| |p - (f (i+1) * g j + f (i+1) * g j)|
    linarith
