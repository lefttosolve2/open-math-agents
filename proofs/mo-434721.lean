import OMAStatements.S_mo_434721

namespace OMA.P_mo_434721

private lemma addChain_le_pow {n r : ℕ} {a : ℕ → ℕ}
    (ha : OMA.S_mo_434721.IsAddChain n r a) : ∀ i, i ≤ r → 1 ≤ a i ∧ a i ≤ 2 ^ i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp [ha.1]
    · obtain ⟨j, k, hkj, hji, heq⟩ := ha.2.2.2 i hi_pos hi
      have hji' : j ≤ r := by omega
      have hki' : k ≤ r := by omega
      obtain ⟨hj1, hj2⟩ := ih j hji hji'
      obtain ⟨hk1, hk2⟩ := ih k (by omega) hki'
      constructor
      · omega
      · have hle_k : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hkj
        have hle_j : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc
          a i = a j + a k := heq
          _ ≤ 2 ^ j + 2 ^ k := Nat.add_le_add hj2 hk2
          _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add_left hle_k _
          _ ≤ 2 ^ (i - 1) + 2 ^ (i - 1) := Nat.add_le_add hle_j hle_j
          _ = 2 ^ ((i - 1) + 1) := by rw [pow_succ', two_mul]
          _ = 2 ^ i := by rw [Nat.sub_add_cancel hi_pos]

private lemma addChain_pos {n r : ℕ} {a : ℕ → ℕ}
    (ha : OMA.S_mo_434721.IsAddChain n r a) : 1 ≤ n := by
  rw [← ha.2.1]
  exact (addChain_le_pow ha r le_rfl).1

private lemma log_le_of_addChain {n r : ℕ} {a : ℕ → ℕ}
    (ha : OMA.S_mo_434721.IsAddChain n r a) : Nat.log 2 n ≤ r := by
  have hn_le : n ≤ 2 ^ r := by
    rw [← ha.2.1]
    exact (addChain_le_pow ha r le_rfl).2
  calc
    Nat.log 2 n ≤ Nat.log 2 (2 ^ r) := Nat.log_mono_right hn_le
    _ = r := Nat.log_pow (by norm_num) r

private lemma isAddChain_pow_two (e : ℕ) :
    OMA.S_mo_434721.IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => ?_, fun i hi1 _ => ?_⟩
  · exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
  · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hi1]

private lemma isAddChain_two_pow_add {e f : ℕ} (hfe : f < e) :
    OMA.S_mo_434721.IsAddChain (2 ^ e + 2 ^ f) (e + 1)
      (fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f) := by
  refine ⟨by simp, by simp, fun i hi => ?_, fun i hi1 hie => ?_⟩
  · by_cases hie : i < e
    · have hi1 : i + 1 ≤ e := hie
      have hi0 : i ≤ e := hie.le
      simp only [hi0, hi1, ↓reduceIte]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self i)
    · have hieq : i = e := by omega
      subst hieq
      simp only [le_rfl, ↓reduceIte, Nat.add_one_le_iff, lt_self_iff_false]
      exact Nat.lt_add_of_pos_right (pow_pos (by norm_num) f)
  · by_cases hie' : i ≤ e
    · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
      have h1 : i - 1 ≤ e := by omega
      simp only [hie', h1, ↓reduceIte]
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hi1]
    · have hieq : i = e + 1 := by omega
      subst hieq
      refine ⟨e, f, hfe.le, Nat.lt_succ_self e, ?_⟩
      simp [hfe.le]

end OMA.P_mo_434721

/-- Proof of the lower bound `l(n) ≥ ⌊log₂ n⌋`, the `s(n) = 0 ↔ n = 2^e` characterization,
and `s(2^e + 2^f) = 1` for `f < e`. -/
theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨fun n r a ha => OMA.P_mo_434721.log_le_of_addChain ha, ?_, ?_⟩
  · intro n hn
    constructor
    · intro hlen
      rcases Nat.eq_zero_or_pos (Nat.log 2 n) with hlog0 | hlog_pos
      · have hlt : n < 2 ^ 1 := by
          by_contra hge
          have hge' : 2 ^ 1 ≤ n := Nat.le_of_not_lt hge
          have : 1 ≤ Nat.log 2 n := by
            simpa [Nat.log_pow (by norm_num : 1 < 2) 1] using Nat.log_mono_right (b := 2) hge'
          omega
        have hn1 : n = 1 := by omega
        exact ⟨0, by simp [hn1]⟩
      · have hne : ({r | ∃ a, OMA.S_mo_434721.IsAddChain n r a}).Nonempty := by
          by_contra hmt
          rw [Set.not_nonempty_iff_eq_empty] at hmt
          have h0 : OMA.S_mo_434721.chainLength n = 0 := by
            simp [OMA.S_mo_434721.chainLength, hmt]
          omega
        have hmem : OMA.S_mo_434721.chainLength n ∈
            {r | ∃ a, OMA.S_mo_434721.IsAddChain n r a} := Nat.sInf_mem hne
        rw [hlen] at hmem
        rcases hmem with ⟨a, ha⟩
        have hle1 : n ≤ 2 ^ Nat.log 2 n := by
          have ha_le := (OMA.P_mo_434721.addChain_le_pow ha (Nat.log 2 n) le_rfl).2
          rwa [ha.2.1] at ha_le
        have hle2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        exact ⟨Nat.log 2 n, le_antisymm hle2 hle1 |>.symm⟩
    · rintro ⟨e, rfl⟩
      have hne : ({r | ∃ a, OMA.S_mo_434721.IsAddChain (2 ^ e) r a}).Nonempty :=
        ⟨e, _, OMA.P_mo_434721.isAddChain_pow_two e⟩
      have hle : OMA.S_mo_434721.chainLength (2 ^ e) ≤ e :=
        Nat.sInf_le ⟨_, OMA.P_mo_434721.isAddChain_pow_two e⟩
      have hge : e ≤ OMA.S_mo_434721.chainLength (2 ^ e) := by
        refine le_csInf hne ?_
        rintro r ⟨a, ha⟩
        simpa [Nat.log_pow (by norm_num : 1 < 2) e] using OMA.P_mo_434721.log_le_of_addChain ha
      rw [Nat.log_pow (by norm_num : 1 < 2) e]
      exact le_antisymm hle hge
  · intro e f hfe
    let n := 2 ^ e + 2 ^ f
    have hlow : 2 ^ e ≤ n := Nat.le_add_right _ _
    have hhigh : n < 2 ^ (e + 1) := by
      have hf_lt : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hfe
      have htwo : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ', two_mul]
      dsimp only [n]
      omega
    have hlog : Nat.log 2 n = e := by
      have h1 : e ≤ Nat.log 2 n := by
        simpa [Nat.log_pow (by norm_num : 1 < 2) e] using Nat.log_mono_right (b := 2) hlow
      have h2 : Nat.log 2 n < e + 1 := Nat.log_lt_of_lt_pow (by positivity) hhigh
      omega
    have hnot_pow : ¬ ∃ k, n = 2 ^ k := by
      rintro ⟨k, hk⟩
      have hlt1 : 2 ^ e < 2 ^ k := by
        rw [← hk]
        exact Nat.lt_add_of_pos_right (pow_pos (by norm_num) f)
      have hlt2 : 2 ^ k < 2 ^ (e + 1) := hk ▸ hhigh
      have hk1 : e < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt1
      have hk2 : k < e + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
      omega
    have hne : ({r | ∃ a, OMA.S_mo_434721.IsAddChain n r a}).Nonempty :=
      ⟨e + 1, _, OMA.P_mo_434721.isAddChain_two_pow_add hfe⟩
    have hle : OMA.S_mo_434721.chainLength n ≤ e + 1 :=
      Nat.sInf_le ⟨_, OMA.P_mo_434721.isAddChain_two_pow_add hfe⟩
    have hge_log : e ≤ OMA.S_mo_434721.chainLength n := by
      refine le_csInf hne ?_
      rintro r ⟨a, ha⟩
      simpa [hlog] using OMA.P_mo_434721.log_le_of_addChain ha
    have hne_log : OMA.S_mo_434721.chainLength n ≠ e := by
      intro hlen
      apply hnot_pow
      have hmem : e ∈ {r | ∃ a, OMA.S_mo_434721.IsAddChain n r a} := hlen ▸ Nat.sInf_mem hne
      rcases hmem with ⟨a, ha⟩
      have hle1 : n ≤ 2 ^ e := by
        have ha_le := (OMA.P_mo_434721.addChain_le_pow ha e le_rfl).2
        rwa [ha.2.1] at ha_le
      have hlt1 : 2 ^ e < n := Nat.lt_add_of_pos_right (pow_pos (by norm_num) f)
      omega
    rw [hlog]
    change OMA.S_mo_434721.chainLength n = e + 1
    omega
