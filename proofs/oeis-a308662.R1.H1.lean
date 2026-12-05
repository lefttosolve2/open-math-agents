import OMAReductions.R_oeis_a308662_R1

namespace OMA.A308662H1

def DATA : ℕ := 0x59c0e3012942b0089806902a8433207981030331462a04dc155272d01a2052026782394290069d08500f406188cc80c3812905501cb8085a2a804b2099c0e3a33105108ba8189a3300592079d103a239022a069c155a5f9061803bd1238168031084d808581b8421885dd0e382f50510089c18982f44292079c1038278061a0bac089a0f1022803bc1778ea903100ad916501b8021805dc187026804b00bcd165a2f406220aa918781e846200a5128981a8031284ac087a1f804900ad80a5026945120bb90cb82cb0b900bcc165822805988aa808701e8041008dd145212d431205d8087812c02200bc8169a26905a80bb814b0229459a85a80a582f105980bbc0eb81a9052a88dc145012d04920aac0cb02ac43e89724369818e4b9204c8167a229059a04b80c501e904120acd10b2131052a09a81690130052888a916702ac045a97a914581b545a206a8167824a0a9a08d8125017403288acc10b027503aa8abd0e5016c052808a80a701f5451a87a810501b505180ac80a781b442a00ab8105a171432806ac147216d03aa0abc12582b003180a34347a1f5051a05c80e5826c039888ac0c721b402e217ac105817104a805bc14701ac031a09cc0e9a271449809bd147826d052006b90c901f4039806cc0c7022c041a89c812981ec041809b80c781d30c9a08b90e9827103a289bc1072270039a06b8129022d042287bd12701ed041a06bc0e901b004a208c80e702120ca008b8109020e0ba207b8107023103a008bc0f78630042207bc10781f004200

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, data =>
    let w := data &&& 32767
    let a := w &&& 7
    let b := (w >>> 3) &&& 3
    let c : ℤ := (((w >>> 5) &&& 31 : ℕ) : ℤ) - 16
    let d : ℤ := (((w >>> 10) &&& 31 : ℕ) : ℤ) - 16
    ((n : ℤ) == (((2 ^ a * 5 ^ b) ^ 2 : ℕ) : ℤ) + c * (3 * c + 1) + d * (3 * d + 2)) &&
    checkAll k (n + 1) (data >>> 15)

theorem checkAll_ok : checkAll 300 1 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ k n data, checkAll k n data = true →
    ∀ m, n ≤ m → m < n + k →
      ∃ a b : ℕ, ∃ c d : ℤ, (m : ℤ) = (((2 ^ a * 5 ^ b) ^ 2 : ℕ) : ℤ) + c * (3 * c + 1) + d * (3 * d + 2) := by
  intro k
  induction k with
  | zero => intro n data _ m h1 h2; omega
  | succ k ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true, beq_iff_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set w := data &&& 32767
      exact ⟨w &&& 7, (w >>> 3) &&& 3,
        (((w >>> 5) &&& 31 : ℕ) : ℤ) - 16,
        (((w >>> 10) &&& 31 : ℕ) : ℤ) - 16, hc.1⟩
    · exact ih (n + 1) (data >>> 15) hc.2 m (by omega) (by omega)

end OMA.A308662H1

theorem OMA.solution : OMA.R_oeis_a308662_R1.H1 := by
  intro n hle hpos
  exact OMA.A308662H1.checkAll_sound 300 1 OMA.A308662H1.DATA OMA.A308662H1.checkAll_ok n hpos (by omega)
