import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2
import Mathlib

noncomputable def erdos1052Tail (U : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x =>
    if h : ∃ y ∈ U, x < y ∧ x ∣ y + 1 then
      Classical.choose h :: erdos1052Tail U k (Classical.choose h)
    else
      []

lemma erdos1052Tail_mem (U : Finset ℕ) :
    ∀ k x, ∀ p ∈ erdos1052Tail U k x, p ∈ U
  | 0, _, _, hp => nomatch hp
  | k + 1, x, p, hp => by
    by_cases h : ∃ y ∈ U, x < y ∧ x ∣ y + 1
    · rw [erdos1052Tail, dif_pos h] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · exact (Classical.choose_spec h).1
      · exact erdos1052Tail_mem U k (Classical.choose h) p htail
    · rw [erdos1052Tail, dif_neg h] at hp
      nomatch hp

lemma erdos1052_isChain (U : Finset ℕ) :
    ∀ k x, (x :: erdos1052Tail U k x).IsChain (fun q p => q < p ∧ q ∣ p + 1)
  | 0, _ => by simp [erdos1052Tail]
  | k + 1, x => by
    by_cases h : ∃ y ∈ U, x < y ∧ x ∣ y + 1
    · rw [erdos1052Tail, dif_pos h]
      exact List.isChain_cons_cons.mpr ⟨(Classical.choose_spec h).2,
        erdos1052_isChain U k (Classical.choose h)⟩
    · rw [erdos1052Tail, dif_neg h]
      simp

lemma erdos1052_mem_step (U : Finset ℕ) :
    ∀ k a, a ∈ U → U.sup id < a + k →
      ∀ r ∈ a :: erdos1052Tail U k a,
      ∀ (h : ∃ y ∈ U, r < y ∧ r ∣ y + 1),
      Classical.choose h ∈ a :: erdos1052Tail U k a
  | 0, a, haU, hlt, _, _, _ => by
    have hsup : a ≤ U.sup id := by simpa using Finset.le_sup (f := id) haU
    omega
  | k + 1, a, haU, hlt, r, hr, h => by
    rcases List.mem_cons.mp hr with rfl | htail
    · rw [erdos1052Tail, dif_pos h]
      simp
    · by_cases ha : ∃ y ∈ U, a < y ∧ a ∣ y + 1
      · rw [erdos1052Tail, dif_pos ha] at htail ⊢
        have hyU : Classical.choose ha ∈ U := (Classical.choose_spec ha).1
        have hay : a < Classical.choose ha := (Classical.choose_spec ha).2.1
        have hmem := erdos1052_mem_step U k (Classical.choose ha) hyU (by omega) r htail h
        exact List.mem_cons.mpr (Or.inr hmem)
      · rw [erdos1052Tail, dif_neg ha] at htail
        nomatch htail

lemma erdos1052_prime_dvd_prod {r : ℕ} (hr : r.Prime) :
    ∀ (T : Finset ℕ), r ∣ (∏ p ∈ T, p) → ∃ q ∈ T, r ∣ q := by
  intro T
  refine Finset.induction_on T ?_ ?_
  · intro h1
    have hle : r ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using h1)
    have h2 : 2 ≤ r := hr.two_le
    omega
  · intro a s has ih hdvd
    rw [Finset.prod_insert has] at hdvd
    rcases hr.dvd_mul.mp hdvd with hra | hrs
    · exact ⟨a, Finset.mem_insert_self a s, hra⟩
    · obtain ⟨q, hqs, hrq⟩ := ih hrs
      exact ⟨q, Finset.mem_insert_of_mem hqs, hrq⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3_H1_R2.H3 := by
  intro b u S U hb hUS hpS hE roots
  have lt_of_dvd_succ : ∀ r p, r ∈ U → p ∈ U → r ∣ p + 1 → r < p := by
    intro r p hr hp hdvd
    obtain ⟨hr3, hrP, _⟩ := hpS r (hUS hr)
    obtain ⟨hp3, hpP, _⟩ := hpS p (hUS hp)
    have hle : r ≤ p + 1 := Nat.le_of_dvd (by omega) hdvd
    have hr2 : r % 2 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hrP).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hp2 : p % 2 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hpP).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hne_eq : r ≠ p := by
      rintro rfl
      rcases hdvd with ⟨c, hc⟩
      rcases c with _ | _ | k
      · simp at hc
      · simp at hc
      · have hexp : r * (k + 2) = r * k + 2 * r := by ring
        rw [hexp] at hc
        omega
    omega
  have succ_unique : ∀ r, r ∈ U → ∀ p₁ p₂, p₁ ∈ U → p₂ ∈ U →
      r ∣ p₁ + 1 → r ∣ p₂ + 1 → p₁ = p₂ := by
    intro r hr p₁ p₂ hp1 hp2 hd1 hd2
    by_contra hne
    have hrS : r ∈ S := hUS hr
    have hp1S : p₁ ∈ S := hUS hp1
    have hp2S : p₂ ∈ S := hUS hp2
    obtain ⟨hr3, hrP, hrb⟩ := hpS r hrS
    have hp2_er : p₂ ∈ S.erase p₁ := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hp2S⟩
    have hprod1 : (1 + p₁) * ∏ p ∈ S.erase p₁, (1 + p) = ∏ p ∈ S, (1 + p) :=
      Finset.mul_prod_erase S (fun p => 1 + p) hp1S
    have hprod2 : (1 + p₂) * ∏ p ∈ (S.erase p₁).erase p₂, (1 + p) =
        ∏ p ∈ S.erase p₁, (1 + p) :=
      Finset.mul_prod_erase (S.erase p₁) (fun p => 1 + p) hp2_er
    obtain ⟨k₁, hk₁⟩ : r ∣ 1 + p₁ := by rwa [Nat.add_comm] at hd1
    obtain ⟨k₂, hk₂⟩ : r ∣ 1 + p₂ := by rwa [Nat.add_comm] at hd2
    have hprod_r : r * ∏ p ∈ S.erase r, p = ∏ p ∈ S, p :=
      Finset.mul_prod_erase S (fun p => p) hrS
    have hsq : r * (r * (u * k₁ * k₂ * ∏ p ∈ (S.erase p₁).erase p₂, (1 + p))) =
        r * ((2 * b) * ∏ p ∈ S.erase r, p) := by
      calc
        r * (r * (u * k₁ * k₂ * ∏ p ∈ (S.erase p₁).erase p₂, (1 + p)))
          = u * ((r * k₁) * ((r * k₂) * ∏ p ∈ (S.erase p₁).erase p₂, (1 + p))) := by ring
        _ = u * ((1 + p₁) * ((1 + p₂) * ∏ p ∈ (S.erase p₁).erase p₂, (1 + p))) := by
          rw [← hk₁, ← hk₂]
        _ = u * (∏ p ∈ S, (1 + p)) := by rw [hprod2, hprod1]
        _ = (2 * b) * ∏ p ∈ S, p := hE
        _ = (2 * b) * (r * ∏ p ∈ S.erase r, p) := by rw [← hprod_r]
        _ = r * ((2 * b) * ∏ p ∈ S.erase r, p) := by ring
    have heq_cancel := Nat.mul_left_cancel (by omega : 0 < r) hsq
    have hdvd_rhs : r ∣ (2 * b) * ∏ p ∈ S.erase r, p := ⟨_, heq_cancel.symm⟩
    rcases hrP.dvd_mul.mp hdvd_rhs with hr2b | hrprod
    · rcases hrP.dvd_mul.mp hr2b with hr2 | hrb'
      · have := Nat.le_of_dvd (by decide) hr2
        omega
      · exact hrb hrb'
    · obtain ⟨q, hq_er, hrq⟩ := erdos1052_prime_dvd_prod hrP (S.erase r) hrprod
      obtain ⟨hqr, hqS⟩ := Finset.mem_erase.mp hq_er
      have hqP : q.Prime := (hpS q hqS).2.1
      rcases (Nat.dvd_prime hqP).mp hrq with h1 | hreq
      · omega
      · exact hqr hreq.symm
  let M : ℕ := U.sup id + 1
  let paths : ℕ → List ℕ := fun r => r :: erdos1052Tail U M r
  refine ⟨paths, ?_, ?_⟩
  · intro p hpU
    suffices hcov : ∀ n, n ∈ U → ∃ r ∈ roots, n ∈ paths r by
      obtain ⟨r, hr_roots, hp_mem⟩ := hcov p hpU
      exact Finset.mem_biUnion.mpr ⟨r, hr_roots, List.mem_toFinset.mpr hp_mem⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hnU
      by_cases hroot : ∀ r ∈ U, ¬ r ∣ n + 1
      · refine ⟨n, Finset.mem_filter.mpr ⟨hnU, hroot⟩, ?_⟩
        simp [paths]
      · obtain ⟨r, hr⟩ := Classical.not_forall.mp hroot
        obtain ⟨hrU, hrdvd_not⟩ := Classical.not_imp.mp hr
        have hrdvd : r ∣ n + 1 := Classical.not_not.mp hrdvd_not
        have hrn : r < n := lt_of_dvd_succ r n hrU hnU hrdvd
        obtain ⟨r₀, hr₀_roots, hr_mem⟩ := ih r hrn hrU
        have hr₀U : r₀ ∈ U := (Finset.mem_filter.mp hr₀_roots).1
        have hex_r : ∃ y ∈ U, r < y ∧ r ∣ y + 1 := ⟨n, hnU, hrn, hrdvd⟩
        have hchoose_mem : Classical.choose hex_r ∈ paths r₀ :=
          erdos1052_mem_step U M r₀ hr₀U (by omega) r hr_mem hex_r
        have hchoose_eq : Classical.choose hex_r = n :=
          succ_unique r hrU (Classical.choose hex_r) n
            (Classical.choose_spec hex_r).1 hnU (Classical.choose_spec hex_r).2.2 hrdvd
        rw [hchoose_eq] at hchoose_mem
        exact ⟨r₀, hr₀_roots, hchoose_mem⟩
  · intro r hr_roots
    have hrU : r ∈ U := (Finset.mem_filter.mp hr_roots).1
    refine ⟨?_, erdos1052_isChain U M r⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact hrU
    · exact erdos1052Tail_mem U M r p htail
