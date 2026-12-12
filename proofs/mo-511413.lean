import OMAStatements.S_mo_511413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511413.main := by
  constructor
  · intro R _ _ I
    constructor
    · rintro ⟨N, hN⟩ x hx
      refine ⟨N, ?_⟩
      have hmem : x ^ N ∈ I ^ N := Ideal.pow_mem_pow hx N
      rw [hN] at hmem
      simpa using hmem
    · intro h
      have hfg : I.FG := IsNoetherian.noetherian I
      obtain ⟨N, hN⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hfg).2
        (fun x hx => (mem_nilradical).2 (h x hx))
      exact ⟨N, by simpa using hN⟩
  · let R : Type := ∀ n : ℕ, ZMod (2 ^ (n + 1))
    let I : Ideal R :=
      { carrier := {a | Set.Finite {n | a n ≠ 0} ∧ ∀ n, IsNilpotent (a n)}
        zero_mem' := ⟨by
          have h0 : {n : ℕ | (0 : R) n ≠ 0} = ∅ := by
            ext n
            simp
          rw [h0]
          exact Set.finite_empty, fun _ => IsNilpotent.zero⟩
        add_mem' := by
          rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
          refine ⟨(ha1.union hb1).subset fun n hn => ?_,
            fun n => (Commute.all _ _).isNilpotent_add (ha2 n) (hb2 n)⟩
          by_contra h
          have ha0 : a n = 0 := by_contra fun ha => h (Or.inl ha)
          have hb0 : b n = 0 := by_contra fun hb => h (Or.inr hb)
          exact hn (by simp [ha0, hb0])
        smul_mem' := by
          rintro c a ⟨ha1, ha2⟩
          refine ⟨ha1.subset fun n hn => ?_,
            fun n => (Commute.all _ _).isNilpotent_mul_left (ha2 n)⟩
          intro h0
          exact hn (by simp [h0]) }
    refine ⟨R, inferInstance, I, ?_, ?_⟩
    · rintro a ⟨ha1, ha2⟩
      choose k hk using ha2
      let M : ℕ := 1 + ha1.toFinset.sup k
      refine ⟨M, funext fun n => ?_⟩
      by_cases hn : n ∈ ha1.toFinset
      · have hle : k n ≤ M := Nat.le_trans (Finset.le_sup hn) (Nat.le_add_left _ _)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [Pi.pow_apply, hd, pow_add, hk n, zero_mul, Pi.zero_apply]
      · have ha0 : a n = 0 := by
          by_contra hne
          exact hn (ha1.mem_toFinset.2 hne)
        have hM : M ≠ 0 := by omega
        rw [Pi.pow_apply, ha0, zero_pow hM, Pi.zero_apply]
    · intro N hN
      let e : R := fun n => if n = N then 2 else 0
      have heI : e ∈ I := by
        refine ⟨(Set.finite_singleton N).subset fun n hn => ?_, fun n => ?_⟩
        · by_contra hne
          have hne' : n ≠ N := by simpa using hne
          have he0 : e n = 0 := if_neg hne'
          exact hn he0
        · by_cases hn : n = N
          · subst hn
            refine ⟨n + 1, ?_⟩
            simp only [e, if_pos rfl]
            norm_cast
            exact ZMod.natCast_self (2 ^ (n + 1))
          · simp [e, hn, IsNilpotent.zero]
      have heN : e ^ N ∈ I ^ N := Ideal.pow_mem_pow heI N
      rw [hN, Ideal.mem_bot] at heN
      have he0 : (e ^ N) N = 0 := congrFun heN N
      simp only [Pi.pow_apply, e, if_pos rfl] at he0
      have hdvd : 2 ^ (N + 1) ∣ 2 ^ N := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Nat.cast_pow] using he0
      have hle : 2 ^ (N + 1) ≤ 2 ^ N := Nat.le_of_dvd (by positivity) hdvd
      have hlt : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
