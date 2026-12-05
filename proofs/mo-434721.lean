import OMAStatements.S_mo_434721
open OMA.S_mo_434721
namespace OMAAux_S_mo_434721

theorem main_aux :
    (∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r) ∧
      (∀ n, 1 ≤ n → (chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e)) ∧
      ∀ e f, f < e → chainLength (2 ^ e + 2 ^ f) = Nat.log 2 (2 ^ e + 2 ^ f) + 1  := by
  have hbound : ∀ n r a, IsAddChain n r a → n ≤ 2 ^ r := by
    rintro n r a ⟨h0, hr, hlt, hadd⟩
    have mono : ∀ j i, j ≤ i → i ≤ r → a j ≤ a i := by
      intro j i h
      induction h with
      | refl => exact fun _ => le_rfl
      | step h ih =>
        intro hs
        exact (ih (by omega)).trans (hlt _ (by omega)).le
    have key : ∀ i, i ≤ r → a i ≤ 2 ^ i := by
      intro i
      induction i with
      | zero => intro _; simp [h0]
      | succ i ih =>
        intro hi
        obtain ⟨j, k, hk, hj, e⟩ := hadd (i+1) (by omega) hi
        have h1 := mono j i (by omega) (by omega)
        have h2 := mono k i (by omega) (by omega)
        have h3 := ih (by omega)
        rw [pow_succ]
        omega
    rw [← hr]
    exact key r le_rfl
  have hlog : ∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r := by
    intro n r a h
    have := Nat.log_mono_right (b := 2) (hbound n r a h)
    rwa [Nat.log_pow one_lt_two] at this
  have hpow : ∀ e, IsAddChain (2^e) e (fun i => 2^i) := by
    intro e
    refine ⟨rfl, rfl, fun i _ => Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i),
      fun i hi _ => ?_⟩
    refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [pow_succ, mul_two]
  have hne : ∀ n, 1 ≤ n → {r | ∃ a, IsAddChain n r a}.Nonempty := by
    intro n hn
    refine ⟨n - 1, fun i => i + 1, rfl, by show n - 1 + 1 = n; omega,
      fun i _ => by show i + 1 < i + 1 + 1; omega, fun i hi _ => ?_⟩
    exact ⟨i - 1, 0, by omega, by omega, by show i + 1 = i - 1 + 1 + (0 + 1); omega⟩
  have hiff : ∀ n, 1 ≤ n → (chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e) := by
    intro n hn
    constructor
    · intro h
      obtain ⟨a, ha⟩ := Nat.sInf_mem (hne n hn)
      have e : sInf {r | ∃ a, IsAddChain n r a} = Nat.log 2 n := h
      rw [e] at ha
      exact ⟨Nat.log 2 n, le_antisymm (hbound _ _ _ ha) (Nat.pow_log_le_self 2 (by omega))⟩
    · rintro ⟨e, rfl⟩
      rw [Nat.log_pow one_lt_two]
      apply le_antisymm
      · exact Nat.sInf_le ⟨_, hpow e⟩
      · refine le_csInf ⟨e, _, hpow e⟩ ?_
        rintro r ⟨a, ha⟩
        have := hlog _ _ _ ha
        rwa [Nat.log_pow one_lt_two] at this
  refine ⟨hlog, hiff, fun e f hfe => ?_⟩
  have h2 : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right one_lt_two hfe
  have hf0 : 0 < 2 ^ f := pow_pos two_pos f
  have hl : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]; omega
  have hchain : IsAddChain (2 ^ e + 2 ^ f) (e + 1)
      (fun i => if i ≤ e then 2^i else 2 ^ e + 2 ^ f) := by
    refine ⟨by simp, by simp, fun i hi => ?_, fun i hi hi' => ?_⟩
    · have hi1 : i ≤ e := by omega
      by_cases h : i + 1 ≤ e
      · simp only [if_pos hi1, if_pos h]
        exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i)
      · have : i = e := by omega
        subst this
        simp only [if_pos hi1, if_neg h]
        omega
    · by_cases h : i ≤ e
      · refine ⟨i - 1, i - 1, le_rfl, by omega, ?_⟩
        have h' : i - 1 ≤ e := by omega
        simp only [if_pos h, if_pos h']
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp [pow_succ, mul_two]
      · refine ⟨e, f, hfe.le, by omega, ?_⟩
        simp only [if_neg h, if_pos le_rfl, if_pos hfe.le]
  have hn1 : 1 ≤ 2 ^ e + 2 ^ f := by omega
  have hle : chainLength (2 ^ e + 2 ^ f) ≤ e + 1 := Nat.sInf_le ⟨_, hchain⟩
  have hge : e ≤ chainLength (2 ^ e + 2 ^ f) := by
    refine le_csInf (hne _ hn1) ?_
    rintro r ⟨a, ha⟩
    have := hlog _ _ _ ha
    rwa [hl] at this
  have hneq : chainLength (2 ^ e + 2 ^ f) ≠ e := by
    intro h
    obtain ⟨k, hk⟩ := (hiff _ hn1).mp (by rw [hl]; exact h)
    have := congrArg (Nat.log 2) hk
    rw [hl, Nat.log_pow one_lt_two] at this
    rw [← this] at hk
    omega
  rw [hl]
  omega
end OMAAux_S_mo_434721

theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by exact @OMAAux_S_mo_434721.main_aux
