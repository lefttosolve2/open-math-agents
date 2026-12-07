import OMAReductions.R_oeis_a103274_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases

namespace A103274Tail

/-! The finite certificate tests primality by a gcd against 447!.
For a composite number at most 200000, its least prime factor is at
most 447, so this test can certify each of the witness remainders. -/

private theorem prime_of_factorial_coprime {n : ℕ} (hn : 2 ≤ n) (hcap : n ≤ 200000)
    (hc : n.Coprime (447 : ℕ).factorial) : n.Prime := by
  by_contra hm
  have hmin := Nat.minFac_sq_le_self (by omega : 0 < n) hm
  have hb : n.minFac ≤ 447 := by
    by_contra! hlarge
    have hpow := Nat.pow_le_pow_left (show 448 ≤ n.minFac by omega) 2
    omega
  have fprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have dvd := Nat.dvd_gcd (Nat.minFac_dvd n) (fprime.dvd_factorial.mpr hb)
  have eq : n.gcd (447 : ℕ).factorial = 1 := hc
  rw [eq] at dvd
  exact fprime.not_dvd_one dvd

private def remainderOK (product p q : ℕ) : Bool :=
  decide (2*q + 2 ≤ p) && decide ((p-2*q).Coprime product)

private def accepts (product : ℕ) (qs : List ℕ) (p : ℕ) : Bool :=
  !(decide (p.Coprime product)) || qs.any (remainderOK product p)

private def blockOK (product : ℕ) (qs : List ℕ) (start size : ℕ) : Bool :=
  (List.range size).all (fun i => accepts product qs (551+2*(start+i)))

private theorem from_accepts {product : ℕ} {qs : List ℕ} {p : ℕ}
    (hprod : product = (447 : ℕ).factorial) (hqs : ∀ q ∈ qs, q.Prime)
    (hlo : 550 < p) (hhi : p ≤ 200000) (hp : p.Prime)
    (ha : accepts product qs p = true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2*q+r := by
  have hc : p.Coprime product := by
    rw [hprod]
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hpSmall := hp.dvd_factorial.mp hd
    omega
  have hex : qs.any (remainderOK product p) = true := by
    simpa [accepts, hc] using ha
  obtain ⟨q, hq, hr⟩ := List.any_eq_true.mp hex
  simp only [remainderOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hprime := prime_of_factorial_coprime (n := p-2*q)
    (by omega : 2 ≤ p-2*q) (by omega : p-2*q ≤ 200000) (hprod ▸ hr.2)
  exact ⟨q, p-2*q, hqs q hq, hprime, by omega⟩

private theorem from_block {product : ℕ} {qs : List ℕ} {start size i : ℕ}
    (h : blockOK product qs start size = true) (hi : i < size) :
    accepts product qs (551+2*(start+i)) = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr hi)

private def qChoices : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277]
private def testProduct : ℕ := 191493523207727120601415087551766204404608484596397087837302416918033571261029442699459456672945910512622972616820713775968406244545878519818592641731975681962693979350300943921205768447779988201714373126009106150075969196334765508675528632076340408544492237655810651247662396834133570016146931813688758459989531435632784097981007102589764098392353215515757134535756955715145429072280907483643294437280583015359413349999080643374114321510646164794589316185047371543232230890057135026460459545808808694206339569172288025165339906305495458139696541940738616182658569397234222888890667096404574245991952186965219276278077025500456133571037175292062683262582446626482739158216986488306277839088414228323796224520805188750492748970471130813282149277135840946940229538208658498078755707806619342620327071187095287734032459800716067328319081029969752649609890763774863102275040613161574072320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem product_eq : testProduct = (447 : ℕ).factorial := by decide +kernel
private theorem qChoices_prime : ∀ q ∈ qChoices, q.Prime := by
  intro q hq
  have all : qChoices.all (fun q => decide q.Prime) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all q hq)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block0 : blockOK testProduct qChoices (1024*0) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block1 : blockOK testProduct qChoices (1024*1) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block2 : blockOK testProduct qChoices (1024*2) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block3 : blockOK testProduct qChoices (1024*3) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block4 : blockOK testProduct qChoices (1024*4) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block5 : blockOK testProduct qChoices (1024*5) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block6 : blockOK testProduct qChoices (1024*6) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block7 : blockOK testProduct qChoices (1024*7) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block8 : blockOK testProduct qChoices (1024*8) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block9 : blockOK testProduct qChoices (1024*9) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block10 : blockOK testProduct qChoices (1024*10) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block11 : blockOK testProduct qChoices (1024*11) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block12 : blockOK testProduct qChoices (1024*12) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block13 : blockOK testProduct qChoices (1024*13) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block14 : blockOK testProduct qChoices (1024*14) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block15 : blockOK testProduct qChoices (1024*15) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block16 : blockOK testProduct qChoices (1024*16) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block17 : blockOK testProduct qChoices (1024*17) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block18 : blockOK testProduct qChoices (1024*18) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block19 : blockOK testProduct qChoices (1024*19) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block20 : blockOK testProduct qChoices (1024*20) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block21 : blockOK testProduct qChoices (1024*21) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block22 : blockOK testProduct qChoices (1024*22) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block23 : blockOK testProduct qChoices (1024*23) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block24 : blockOK testProduct qChoices (1024*24) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block25 : blockOK testProduct qChoices (1024*25) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block26 : blockOK testProduct qChoices (1024*26) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block27 : blockOK testProduct qChoices (1024*27) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block28 : blockOK testProduct qChoices (1024*28) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block29 : blockOK testProduct qChoices (1024*29) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block30 : blockOK testProduct qChoices (1024*30) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block31 : blockOK testProduct qChoices (1024*31) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block32 : blockOK testProduct qChoices (1024*32) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block33 : blockOK testProduct qChoices (1024*33) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block34 : blockOK testProduct qChoices (1024*34) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block35 : blockOK testProduct qChoices (1024*35) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block36 : blockOK testProduct qChoices (1024*36) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block37 : blockOK testProduct qChoices (1024*37) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block38 : blockOK testProduct qChoices (1024*38) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block39 : blockOK testProduct qChoices (1024*39) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block40 : blockOK testProduct qChoices (1024*40) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block41 : blockOK testProduct qChoices (1024*41) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block42 : blockOK testProduct qChoices (1024*42) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block43 : blockOK testProduct qChoices (1024*43) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block44 : blockOK testProduct qChoices (1024*44) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block45 : blockOK testProduct qChoices (1024*45) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block46 : blockOK testProduct qChoices (1024*46) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block47 : blockOK testProduct qChoices (1024*47) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block48 : blockOK testProduct qChoices (1024*48) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block49 : blockOK testProduct qChoices (1024*49) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block50 : blockOK testProduct qChoices (1024*50) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block51 : blockOK testProduct qChoices (1024*51) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block52 : blockOK testProduct qChoices (1024*52) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block53 : blockOK testProduct qChoices (1024*53) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block54 : blockOK testProduct qChoices (1024*54) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block55 : blockOK testProduct qChoices (1024*55) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block56 : blockOK testProduct qChoices (1024*56) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block57 : blockOK testProduct qChoices (1024*57) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block58 : blockOK testProduct qChoices (1024*58) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block59 : blockOK testProduct qChoices (1024*59) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block60 : blockOK testProduct qChoices (1024*60) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block61 : blockOK testProduct qChoices (1024*61) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block62 : blockOK testProduct qChoices (1024*62) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block63 : blockOK testProduct qChoices (1024*63) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block64 : blockOK testProduct qChoices (1024*64) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block65 : blockOK testProduct qChoices (1024*65) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block66 : blockOK testProduct qChoices (1024*66) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block67 : blockOK testProduct qChoices (1024*67) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block68 : blockOK testProduct qChoices (1024*68) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block69 : blockOK testProduct qChoices (1024*69) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block70 : blockOK testProduct qChoices (1024*70) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block71 : blockOK testProduct qChoices (1024*71) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block72 : blockOK testProduct qChoices (1024*72) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block73 : blockOK testProduct qChoices (1024*73) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block74 : blockOK testProduct qChoices (1024*74) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block75 : blockOK testProduct qChoices (1024*75) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block76 : blockOK testProduct qChoices (1024*76) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block77 : blockOK testProduct qChoices (1024*77) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block78 : blockOK testProduct qChoices (1024*78) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block79 : blockOK testProduct qChoices (1024*79) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block80 : blockOK testProduct qChoices (1024*80) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block81 : blockOK testProduct qChoices (1024*81) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block82 : blockOK testProduct qChoices (1024*82) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block83 : blockOK testProduct qChoices (1024*83) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block84 : blockOK testProduct qChoices (1024*84) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block85 : blockOK testProduct qChoices (1024*85) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block86 : blockOK testProduct qChoices (1024*86) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block87 : blockOK testProduct qChoices (1024*87) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block88 : blockOK testProduct qChoices (1024*88) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block89 : blockOK testProduct qChoices (1024*89) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block90 : blockOK testProduct qChoices (1024*90) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block91 : blockOK testProduct qChoices (1024*91) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block92 : blockOK testProduct qChoices (1024*92) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block93 : blockOK testProduct qChoices (1024*93) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block94 : blockOK testProduct qChoices (1024*94) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block95 : blockOK testProduct qChoices (1024*95) 1024 = true := by
  decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem block96 : blockOK testProduct qChoices (1024*96) 1024 = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem lastBlock : blockOK testProduct qChoices (1024*97) 397 = true := by
  decide +kernel

private theorem allBlocks (k : ℕ) (hk : k < 97) :
    blockOK testProduct qChoices (1024*k) 1024 = true := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96

private theorem finite : OMA.R_oeis_a103274_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let i := (p-551)/2
  have hindex : p = 551+2*i := by dsimp [i]; omega
  let k := i/1024
  let j := i%1024
  have hindex2 : i = 1024*k+j := by dsimp [k, j]; omega
  by_cases hk : k < 97
  · have hj : j < 1024 := Nat.mod_lt _ (by decide)
    have hworked := from_block (allBlocks k hk) hj
    rw [← hindex2, ← hindex] at hworked
    exact from_accepts product_eq qChoices_prime hlo (by omega) hp hworked
  · have hlast : k = 97 := by dsimp [k] at *; omega
    have hj : j < 397 := by omega
    have hworked := from_block lastBlock hj
    rw [← hlast, ← hindex2, ← hindex] at hworked
    exact from_accepts product_eq qChoices_prime hlo (by omega) hp hworked

end A103274Tail

theorem OMA.solution : OMA.R_oeis_a103274_R1_H2_R1_H2_R1.H1 := A103274Tail.finite
