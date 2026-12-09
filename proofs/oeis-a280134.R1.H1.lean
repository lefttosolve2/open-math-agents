import OMAReductions.R_oeis_a280134_R1
import Mathlib

private def rt (m : ℕ) : ℕ :=
  [8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun r b => if (r + b) * (r + b) ≤ m then r + b else r) 0

private def pr (m : ℕ) : Bool :=
  2 < m && m % 2 != 0 && m < (rt m + 1) * (rt m + 1) &&
    (List.range (rt m / 2)).all fun i => m % (2 * i + 3) != 0

private lemma ps {m : ℕ} (h : pr m = true) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨h2, ho⟩, hm⟩, h⟩ := h
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  have z := Nat.mod_eq_zero_of_dvd hdvd
  by_cases e : d % 2 = 0
  · have := Nat.mod_mod_of_dvd m (Nat.dvd_of_mod_eq_zero e)
    omega
  · have l : d < rt m + 1 := by nlinarith
    have := h ((d - 3) / 2) (by omega)
    rw [show 2 * ((d - 3) / 2) + 3 = d by omega] at this
    exact this z

private def F : ℕ := 64034522846623895262347970319503005850702583026002959458684445942802397169186831436278478647463264676294350575035856810848298162883517435228961988646802997937341654150838162426461942352307046244325015114448670890662773914918117331955996440709549671345290477020322434911210797593280795101545372667251627877890009349763765710326350331533965349868386831339352024373788157786791506311858702618270169819740062983025308591298346162272304558339520759611505302236086810433297255194852674432232438669948422404232599805551610635942376961399231917134063858996537970147827206606320217379472010321356624613809077942304597360699567595836096158715129913822286578579549361617654480453222007825818400848436415591229454275384803558374518022675900061399560145595206127211192918105032491008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma hF : F = Nat.factorial 400 := by decide +kernel

private abbrev Q (m : ℕ) : Prop := (400 < m ∧ m < 160801 ∧ Nat.gcd m F = 1) ∨ pr m = true

private lemma pq {m : ℕ} (h : Q m) : m.Prime := by
  rcases h with ⟨h1, hm, h⟩ | h
  · rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun d hd hs hdvd => ?_⟩
    have := Nat.le_sqrt.1 hs
    have e : d ∣ F := by
      rw [hF]
      exact Nat.dvd_factorial (by omega) (by nlinarith)
    have := Nat.dvd_gcd hdvd e
    rw [h] at this
    have := Nat.le_of_dvd one_pos this
    omega
  · exact ps h

private abbrev A (j : ℕ) : Prop :=
  ∃ k < 152, k < j + 11 ∧ 4 * k + 3 ≤ j + 11 ∧ pr (4 * k + 3) = true ∧ Q (4 * (j + 11 - k - 1) + 3)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a280134_R1.H1 := by
  have : ∀ a < 100, ∀ i < 300, A (a * 300 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro n _ hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 11 := ⟨n - 11, by omega⟩
  have h := this (j / 300) (by omega) (j % 300) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨k, -, a, b, c, d⟩ := h
  exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 a, b, ps c, pq d⟩⟩
