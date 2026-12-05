import OMAReductions.R_oeis_a306606_R1

namespace OMA.A306606H1

def DATA : ℕ := 0x93489389067020cde229bc0529a066f10cde019c005388867100ce00193484e998dee5149a4193406f7285d3313de8d93d42e99860e5149a219340307285f2523da628b4c719a15ed30c26857cd091698a125241a628b4c2e72120d30be68374c86f9285d3023dc8a7cd04e990a12513e68174c830928633413da047390319a05d3014268174c42e9805ed01bdea28b4852998def50c5a418b406f6885ed00c1ea28bd43299860f50c5a218b403068860d00be64874902e82161145bdc8894c4b29911cf423e62884ccce8a11d0423e66594c86e7a0e5302426287450729909cf414266594c82e7a05d0413e60774502e820653013e66394c43298061313bdc867ccc51998e4f433e6617cc0ce718a333141c86738c319985ee42c26618cc8b29209f312be64494902e91920e42bdc847388919911f321be624748c717211ee41be6428cc86e9189f320bdc82748c319909ee40b9c418cc8327a05f310be6018b903282060e40b9c2173803198061310c2601744c6e818dcf313a44374848e7985d0313e482744c2e8185f240ba4417480719209ee24424828c902e900a1240ba42174802e81122f423de8373c86e7891f141ba2437bd04e7909d0023de8173c82e8109f140ba2417408317a05cf0141e8173c42e78061140ba22174402e80060e03bdc628b8c72818dee30ca4439484927986503141c628b8c3281860e30ca44194806f7095ee223e2669484529009f231ca42194802f710dee123e46293c8727891f230c5c4394086f7105ee01c246293c832810a1230c5c4194082f7085ee00bde6393c4327806500145c218b803280060e00bde617c0c51818df130be06183cc4f9106303141e618c4c3181861130c64418c806f9085f200be0448c8451900a1211464218c803090861200bde428bc8717891ef20be0428c086f8905f020bde228bc8318109ef10bde018c082f8885f100be0018bc43178060f10c1e018c403180061100c2001

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, n, data =>
    let w := data &&& 524287
    let ww := w &&& 31
    let xx := (w >>> 5) &&& 15
    let yy : ℤ := (((w >>> 9) &&& 31 : ℕ) : ℤ) - 16
    let zz : ℤ := (((w >>> 14) &&& 31 : ℕ) : ℤ) - 16
    decide (0 < ww) &&
    (((ww : ℤ) ^ 2 + OMA.S_oeis_a306606.T (xx : ℤ) ^ 2 +
      OMA.S_oeis_a306606.Pen yy ^ 2 + 2 * OMA.S_oeis_a306606.Pen zz ^ 2) == (n : ℤ)) &&
    checkAll c (n + 1) (data >>> 19)

theorem checkAll_ok : checkAll 300 1 DATA = true := by decide +kernel

theorem checkAll_sound : ∀ c n data, checkAll c n data = true →
    ∀ m, n ≤ m → m < n + c →
      ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
        (w : ℤ) ^ 2 + OMA.S_oeis_a306606.T (x : ℤ) ^ 2 +
        OMA.S_oeis_a306606.Pen y ^ 2 + 2 * OMA.S_oeis_a306606.Pen z ^ 2 = (m : ℤ) := by
  intro c
  induction c with
  | zero => intro n data _ m h1 h2; omega
  | succ c ih =>
    intro n data hc m h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · set w := data &&& 524287
      exact ⟨w &&& 31, (w >>> 5) &&& 15,
        (((w >>> 9) &&& 31 : ℕ) : ℤ) - 16,
        (((w >>> 14) &&& 31 : ℕ) : ℤ) - 16,
        hc.1.1, hc.1.2⟩
    · exact ih (n + 1) (data >>> 19) hc.2 m (by omega) (by omega)

end OMA.A306606H1

theorem OMA.solution : OMA.R_oeis_a306606_R1.H1 := by
  intro n hle hpos
  exact OMA.A306606H1.checkAll_sound 300 1 OMA.A306606H1.DATA OMA.A306606H1.checkAll_ok n hpos (by omega)
