import OMAReductions.R_oeis_a141832_R1

namespace OMA.A141832H1

def DATA : ℕ := 0x1d1a1f29191a1f191f191b181f18191a171717171b17171637171716151517161514191619151f131313171313161b12131213111111111121101110111011100f101310110e110e11100d0d0d0d110f0d0d0d0c190c0b0b0b0b0b0b0b0a0d0c110a090b09090b090b080d080b09070707070b06090707070705050505070504050409040503030403030502030203020501010101

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let k := data &&& 255
    decide (1 ≤ k) && decide (k < n) && (Nat.gcd k n == 1) &&
    decide ((OMA.S_oeis_a141832.quots n k).foldr max 0 ≤ 5) &&
    checkAll c (n + 1) (data >>> 8)

theorem checkAll_ok : checkAll 149 2 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ m, n ≤ m → m < n + c →
      ∃ k : ℕ, 1 ≤ k ∧ k < m ∧ Nat.Coprime k m ∧ (OMA.S_oeis_a141832.quots m k).foldr max 0 ≤ 5 := by
  intro c
  induction c with
  | zero => intro n data _ m h1 h2; omega
  | succ c ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact ⟨data &&& 255, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2⟩
    · exact ih (n + 1) (data >>> 8) hc.2 m (by omega) (by omega)

end OMA.A141832H1

theorem OMA.solution : OMA.R_oeis_a141832_R1.H1 := by
  intro n h2 h150
  exact OMA.A141832H1.checkAll_sound 149 2 OMA.A141832H1.DATA OMA.A141832H1.checkAll_ok n h2 (by omega)
