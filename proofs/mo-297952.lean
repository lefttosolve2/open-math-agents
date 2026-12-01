import OMAStatements.S_mo_297952
import Mathlib

open OMA.S_mo_297952
private def step (n : ℕ) := n + 1 + (if n % 3 = 1 then 1 else 0)
private def grow (n : ℕ) := step^[n] 0
private def seqn (n : ℕ) := grow^[n] 2
private lemma form (n : ℕ) : grow n = 3*(n/2) + n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold grow at *
    rw [Function.iterate_succ_apply', ih]
    unfold step
    split <;> omega
private lemma recu (n : ℕ) : 2*seqn (n+1) + seqn n % 2 = 3*seqn n := by
  change 2 * grow^[n+1] 2 + seqn n % 2 = _
  rw [Function.iterate_succ_apply', form]
  change 2*(3*(seqn n/2)+seqn n%2)+seqn n%2 = _
  omega
private lemma inc (n : ℕ) : 2 ≤ seqn n ∧ seqn n < seqn (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => have := recu (n+1); omega

theorem OMA.solution : type_of% @OMA.S_mo_297952.main := by
  refine ⟨fun n => seqn n % 2, ?_, ⟨1, fun n => by change seqn n % 2 ≤ 1; omega⟩, ?_⟩
  · intro P h
    obtain ⟨z,o,i,s,c⟩ := h
    have comp {f g : ℕ → ℕ} (a : P f) (b : P g) : P (fun n => f (g n)) := by simpa using c f (fun _ => 1) g a o b
    have test : P (fun n => if n=0 then 1 else 0) := by
      convert c (fun _ => 0) id (fun _ => 1) z i o using 1
      funext n; cases n <;> simp [Function.iterate_succ_apply']
    have par : P (fun n => n%2) := by
      convert c _ id (fun _ => 0) test i z using 1
      funext n; simp only [id_eq]; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ← ih]; split <;> omega
    have add {f g : ℕ → ℕ} (a : P f) (b : P g) : P (fun n => g n + f n) := by simpa only [Nat.succ_iterate] using c Nat.succ f g s a b
    have reset : P (fun n => if (n+1)%2=0 then n+1 else 0) := by
      convert c (fun _ => 0) _ Nat.succ z (comp par s) s using 1
      funext n; rcases Nat.mod_two_eq_zero_or_one (n+1) with h|h <;> simp [h]
    have tri : P (fun n => n%3) := by
      convert c _ id (fun _ => 0) (add test reset) i z using 1
      funext n; simp only [id_eq]; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ← ih]; split <;> split <;> omega
    have st : P step := by
      convert add (comp par tri) s using 1
      funext n; unfold step; split <;> omega
    have gr : P grow := c step id (fun _ => 0) st i z
    exact comp par (c grow id (fun _ => 2) gr i (comp s o))
  · rintro ⟨N,p,hp,h⟩
    have mono := strictMono_nat_of_lt_succ (fun n => (inc n).2)
    let d := fun n => seqn (n+p) - seqn n
    have dr (n : ℕ) (hn : n ≥ N) : 2 * d (n+1) = 3 * d n := by
      have a := recu n
      have b := recu (n+p)
      have e := h n hn
      dsimp only at e
      have u := mono (show n < n+p by omega)
      have v := mono (show n+1 < n+1+p by omega)
      dsimp [d]; rw [show n+1+p=n+p+1 by omega] at *; omega
    have divi (k : ℕ) : ∀ n ≥ N, 2^k ∣ d n := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro n hn
        apply Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left (k+1) (show Nat.Coprime 2 3 by decide))
        rw [← dr n hn]
        obtain ⟨w,hw⟩ := ih (n+1) (by omega)
        exact ⟨w, by rw [hw,pow_succ]; ring⟩
    have pos : 0 < d N := Nat.sub_pos_of_lt (mono (by omega : N < N+p))
    have := Nat.le_of_dvd pos (divi (d N) N le_rfl)
    exact (Nat.not_le_of_gt Nat.lt_two_pow_self) this
