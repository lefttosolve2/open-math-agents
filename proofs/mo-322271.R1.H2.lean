import OMAReductions.R_mo_322271_R1
import Mathlib
/-! Finite certificate for the residual nonsquarefree range. A witness for a
small cofactor scales by the odd prime. The remaining cofactors use packed
pairs of coordinates; Lean reconstructs the third and checks the equality,
ordering, and parity. Prime screening only needs the no-false-negative
direction. All scans are checked by kernel reduction. -/

namespace SurgeMO322271

def modOk (n : Nat) : Bool := n % 4 == 1 || n % 4 == 2

def nearRoot (n : Nat) : Nat :=
  let rec step : Nat → Nat → Nat
    | 0, g => g
    | k + 1, g =>
      let b := (g + n / g) / 2
      if b < g then step k b else g
  if n ≤ 1 then n else
    step 16 (if n < 65536 then 256 else if n < 16777216 then 4096 else 32768)

def check (i n x y : Nat) : Bool :=
  let z := nearRoot (n - (x*x+y*y))
  (x ≤ y && y ≤ z && x*x+y*y+z*z == n) &&
    ((if i == 0 then x else if i == 1 then y else z) % 2 == n % 2)

def trial (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, q => if p < q*q then true else p % q != 0 && trial p k (q+2)

def need (p : Nat) : Bool := (p % 2 == 1) && (p != 1) && trial p 80 3

def xParity (i n : Nat) : Nat := if i = 0 then n % 2 else 1 - n % 2

def yParity (i n : Nat) : Nat := if i = 1 then n % 2 else 1 - n % 2

def compactX (word : Nat) : Nat := if word % 16 = 15 then (word / 16) % 128 else word % 16

def compactTail (word : Nat) : Nat := word / (if word % 16 = 15 then 2048 else 16)

def primeTableLen : Nat := 12800
def primeTable : Nat := 0x825808028100000064a44041804024225008360000225221000241909004a4084080802c020021940840161008201148020848205020200209124100044100801005024221008a00140324041304008820000800144240120308040a08b49124209025048829020008261244a0800d12082024896004000c264000b40948205a21900208008104040804001820124840b04201001009a20244041020104845a0c329108021804808120024320000940148804304a2190420116032000034026100420182024880082420c02400014116c104020000a0106902906030494106502124080804880402084510c02814102424184082010820c000b0c308960009a05348100008104a4580012016800122004012100d109225008120801300045b0806014110880584480880000c020304b4106102080400c101048001064208300160001840144a0086922500084022080c100804a0834092920804414026102c12182084480180122180120880814c104221848020000009204904861001209264848b6810532000020422080910824134006012030080004ca0102402880120410006c100021004000129020224104821044200200800940008301a04208029149020a0114082080d20c020b00a4904420802434c00882030d800200329060109864108041061004064008308809001821800140860328041004209925009041808b48044224a0130000804400d064044008121120200248b2100930100494806094400106410010014120800530082980c105000248900840024a00340929000209821204020009028064800b40000304044940b6800800484030400814920ca01000048925024821b4000014520d821048060844204040a00921141020844a0c20184910c265008908049020821908121128220040a00040825109000944301105220205144929128101020a04b2000c001a64a0404084020c245148300801205804208001900204200a04a40001005840900a01860005000308960168100860044220164009860b4c200809120240840808108104224908029060204001940a0900110882180014914500482520004092800d805244820165128000208260844201205008848804124a01308248809304244944809028228841a00140900208a2430c101120001a24004b2800c009a0014012184832502484014004d224825800041060308a0080082802910006004404990500520410484080c008a41044829140020200b0c201068025061840100109120221800241901324240004221008129060140149045024a20044001808304205a00b00044008204b0886080d12500410082894432004530432006000c000240221901205041904a0910520c02520c00886020906520810000512084090496006c321240900268144021a0080c120941220a40a4024100110982034c001904229000240160864305005008929049128a24048340860221005848820001205065000308908008240b40a4012c30804114810012422c821204009808001060a44120169020824800a00068205205148a00940205064a0c32892110ca0190080900800806030830810002522134090804400c824004208141120a4494c300025101064808b4010c301800a0426184832020104402990d008800108a0180120022124c84892430426484022916002104430882184902522014012000810500480c329941224845000268024229021b4c04000422920014c160164009a41a4492000502102480c82002d008221140900049304a0110406194902c244b04240824200040a0cb4004402980410484996020124404830016902180494806082402122184000890c32186190800806812c041304809801325820040141965008a0434086012810c80124422902c101244a4086106132c24110036880802406030c141949300041b0022890520d00080c200941208a0510c001928104224844029128101a60840a2184d12d24584082880c100265108040029104a04904a69025320060a48b0116022500100886980c10d82420430916912006030092086d204044108348049221821a0034802132ca05144a4110412d841344b4084022480004c169960108264a0892110c009224b4026184c328244940928845005a05a04361821028a45244221128325841a4c90992120182514416894c308a25244b0902d021a6490cb4106c325261940b6894d325a65b7

def fastNeed (p : Nat) : Bool :=
  let j := (p-3)/2
  if j < primeTableLen then primeTable.testBit j else need p

def scan (i cutoff m yBase : Nat) : Nat → Nat → Nat → Bool
  | _, 0, word => word == 0
  | p, n+1, word =>
    let t := p*p*m
    if cutoff < t && fastNeed p then
      check i t (2 * compactX word + xParity i t)
        (2 * (compactTail word % yBase) + yParity i t) &&
        scan i cutoff m yBase (p+2) n (compactTail word / yBase)
    else scan i cutoff m yBase (p+2) n word

end SurgeMO322271

namespace SurgeMO322271

private def RP (i n : Nat) : Prop :=
  ∃ x y z : Nat, x ≤ y ∧ y ≤ z ∧ x*x+y*y+z*z = n ∧
    (if i = 0 then x else if i = 1 then y else z) % 2 = n % 2

private theorem check_sound {i n x y : Nat} (h : check i n x y = true) : RP i n := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨x, y, nearRoot (n - (x*x+y*y)), h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem trial_prime {p : Nat} (hp : p.Prime) (k q : Nat) (hq : 3 ≤ q) :
    trial p k q = true := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    by_cases hlt : p < q*q
    · simp [trial, hlt]
    · have hqp : q < p := by nlinarith
      have hm : p % q ≠ 0 := by
        intro h
        rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega
      simp [trial, hlt, hm, ih (q+2) (by omega)]

private theorem need_prime {p : Nat} (hp : p.Prime) (hodd : p % 2 = 1) : need p = true := by
  have h2 := hp.two_le
  have h1 : p ≠ 1 := by omega
  simp [need, hodd, h1, trial_prime hp 80 3 (by decide)]

private def maskScan (j : Nat) : Nat → Bool
  | 0 => true
  | t+1 => (!need (3+2*j) || primeTable.testBit j) && maskScan (j+1) t

private def MaskSpec (s t : Nat) : Prop :=
  ∀ j < t, need (3+2*(s+j)) = true → primeTable.testBit (s+j) = true

private theorem mask_sound {s t : Nat} (h : maskScan s t = true) : MaskSpec s t := by
  induction t generalizing s with
  | zero => intro j hj; omega
  | succ t ih =>
    rw [maskScan, Bool.and_eq_true] at h
    intro j hj hp
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hp ⊢
      simpa [hp] using h.1
    | succ j =>
      have he : s+(j+1) = s+1+j := by omega
      rw [he] at hp ⊢
      exact ih h.2 j (by omega) hp

private theorem mask_join {s a b : Nat} (ha : MaskSpec s a)
    (hb : MaskSpec (s+a) b) : MaskSpec s (a+b) := by
  intro j hj hp
  by_cases h : j < a
  · exact ha j h hp
  · have he : s+j = s+a+(j-a) := by omega
    rw [he] at hp ⊢
    exact hb (j-a) (by omega) hp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask0 : MaskSpec 0 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask256 : MaskSpec 256 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask512 : MaskSpec 512 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask768 : MaskSpec 768 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask1024 : MaskSpec 1024 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask1280 : MaskSpec 1280 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask1536 : MaskSpec 1536 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask1792 : MaskSpec 1792 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask2048 : MaskSpec 2048 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask2304 : MaskSpec 2304 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask2560 : MaskSpec 2560 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask2816 : MaskSpec 2816 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask3072 : MaskSpec 3072 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask3328 : MaskSpec 3328 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask3584 : MaskSpec 3584 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask3840 : MaskSpec 3840 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask4096 : MaskSpec 4096 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask4352 : MaskSpec 4352 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask4608 : MaskSpec 4608 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask4864 : MaskSpec 4864 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask5120 : MaskSpec 5120 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask5376 : MaskSpec 5376 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask5632 : MaskSpec 5632 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask5888 : MaskSpec 5888 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask6144 : MaskSpec 6144 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask6400 : MaskSpec 6400 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask6656 : MaskSpec 6656 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask6912 : MaskSpec 6912 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask7168 : MaskSpec 7168 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask7424 : MaskSpec 7424 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask7680 : MaskSpec 7680 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask7936 : MaskSpec 7936 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask8192 : MaskSpec 8192 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask8448 : MaskSpec 8448 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask8704 : MaskSpec 8704 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask8960 : MaskSpec 8960 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask9216 : MaskSpec 9216 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask9472 : MaskSpec 9472 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask9728 : MaskSpec 9728 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask9984 : MaskSpec 9984 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask10240 : MaskSpec 10240 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask10496 : MaskSpec 10496 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask10752 : MaskSpec 10752 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask11008 : MaskSpec 11008 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask11264 : MaskSpec 11264 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask11520 : MaskSpec 11520 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask11776 : MaskSpec 11776 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask12032 : MaskSpec 12032 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask12288 : MaskSpec 12288 256 := mask_sound (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem mask12544 : MaskSpec 12544 256 := mask_sound (by decide +kernel)
private theorem primeMask_all : MaskSpec 0 primeTableLen :=
  (mask_join (mask_join (mask_join (mask_join (mask_join mask0 (mask_join mask256 mask512)) (mask_join mask768 (mask_join mask1024 mask1280))) (mask_join (mask_join mask1536 (mask_join mask1792 mask2048)) (mask_join mask2304 (mask_join mask2560 mask2816)))) (mask_join (mask_join (mask_join mask3072 (mask_join mask3328 mask3584)) (mask_join mask3840 (mask_join mask4096 mask4352))) (mask_join (mask_join mask4608 (mask_join mask4864 mask5120)) (mask_join (mask_join mask5376 mask5632) (mask_join mask5888 mask6144))))) (mask_join (mask_join (mask_join (mask_join mask6400 (mask_join mask6656 mask6912)) (mask_join mask7168 (mask_join mask7424 mask7680))) (mask_join (mask_join mask7936 (mask_join mask8192 mask8448)) (mask_join mask8704 (mask_join mask8960 mask9216)))) (mask_join (mask_join (mask_join mask9472 (mask_join mask9728 mask9984)) (mask_join mask10240 (mask_join mask10496 mask10752))) (mask_join (mask_join mask11008 (mask_join mask11264 mask11520)) (mask_join (mask_join mask11776 mask12032) (mask_join mask12288 mask12544))))))

private theorem fastNeed_prime {p : Nat} (hp : p.Prime) (ho : p % 2 = 1) : fastNeed p = true := by
  let j := (p-3)/2
  have p2 := hp.two_le
  have he : p = 3+2*j := by dsimp [j]; omega
  have hn := need_prime hp ho
  unfold fastNeed
  by_cases hj : j < primeTableLen
  · rw [if_pos hj]
    simpa only [zero_add, j] using
      primeMask_all j hj (by simpa only [zero_add, ← he] using hn)
  · rwa [if_neg hj]


private def Span (i c m p0 len : Nat) : Prop :=
  ∀ j < len, (p0+2*j).Prime → (p0+2*j)%2 = 1 →
    c < (p0+2*j)*(p0+2*j)*m → RP i ((p0+2*j)*(p0+2*j)*m)

private theorem scan_sound {i c m yBase p0 len word : Nat} (h : scan i c m yBase p0 len word = true) :
    Span i c m p0 len := by
  induction len generalizing p0 word with
  | zero => intro j hj; omega
  | succ len ih =>
    by_cases ht : c < p0*p0*m ∧ fastNeed p0 = true
    · have hh : check i (p0*p0*m) (2 * compactX word + xParity i (p0*p0*m))
          (2 * (compactTail word % yBase) + yParity i (p0*p0*m)) = true ∧
          scan i c m yBase (p0+2) len (compactTail word / yBase) = true := by
        simpa [scan, ht.1, ht.2] using h
      intro j hj hp ho hc
      cases j with
      | zero => simpa using check_sound hh.1
      | succ j =>
        have e : p0 + 2*(j+1) = p0+2+2*j := by omega
        rw [e] at hp ho hc ⊢
        exact ih hh.2 j (by omega) hp ho hc
    · have hh : scan i c m yBase (p0+2) len word = true := by
        by_cases hc : c < p0*p0*m
        · have hb : fastNeed p0 = false := Bool.eq_false_iff.mpr (fun x => ht ⟨hc, x⟩)
          simpa [scan, hc, hb] using h
        · simpa [scan, hc] using h
      intro j hj hp ho hc
      cases j with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at hp ho hc
        exact (ht ⟨hc, fastNeed_prime hp ho⟩).elim
      | succ j =>
        have e : p0 + 2*(j+1) = p0+2+2*j := by omega
        rw [e] at hp ho hc ⊢
        exact ih hh j (by omega) hp ho hc

private theorem span_join {i c m p a b : Nat} (ha : Span i c m p a)
    (hb : Span i c m (p+2*a) b) : Span i c m p (a+b) := by
  intro j hj hp ho hc
  by_cases h : j < a
  · exact ha j h hp ho hc
  · have e : p + 2*j = p+2*a+2*(j-a) := by omega
    rw [e] at hp ho hc ⊢
    exact hb (j-a) (by omega) hp ho hc

private theorem span_use {i c m len p : Nat} (h : Span i c m 3 len)
    (hp : p.Prime) (ho : p%2 = 1) (hc : c < p*p*m) (hb : p < 3+2*len) : RP i (p*p*m) := by
  have h2 := hp.two_le
  have he : p = 3 + 2*((p-3)/2) := by omega
  have hj : (p-3)/2 < len := by omega
  rw [he] at hp ho hc ⊢
  exact h _ hj hp ho hc

private def smallscan (i : Nat) (bad : List Nat) : Nat → Nat → Nat → Bool
  | _, 0, word => word == 0
  | m, n+1, word =>
    if modOk m && !bad.contains m then
      check i m (2 * (word % 64) + xParity i m) (2 * ((word / 64) % 64) + yParity i m) &&
        smallscan i bad (m+1) n (word / 4096)
    else smallscan i bad (m+1) n word

private def SmallSpan (i : Nat) (bad : List Nat) (s len : Nat) : Prop :=
  ∀ j < len, modOk (s+j) = true → (s+j) ∉ bad → RP i (s+j)

private theorem small_sound {i s len word : Nat} {bad : List Nat}
    (h : smallscan i bad s len word = true) : SmallSpan i bad s len := by
  induction len generalizing s word with
  | zero => intro j hj; omega
  | succ len ih =>
    by_cases ht : modOk s = true ∧ s ∉ bad
    · have hh : check i s (2 * (word % 64) + xParity i s) (2 * ((word / 64) % 64) + yParity i s) = true ∧
          smallscan i bad (s+1) len (word / 4096) = true := by
        simpa [smallscan, ht.1, List.contains_eq_mem, ht.2] using h
      intro j hj hm hb
      cases j with
      | zero => simpa using check_sound hh.1
      | succ j =>
        have e : s+(j+1) = s+1+j := by omega
        rw [e] at hm hb ⊢
        exact ih hh.2 j (by omega) hm hb
    · have hh : smallscan i bad (s+1) len word = true := by
        by_cases h1 : modOk s = true
        · have h2 : s ∈ bad := by by_contra hn; exact ht ⟨h1, hn⟩
          simpa [smallscan, h1, List.contains_eq_mem, h2] using h
        · have h2 : modOk s = false := Bool.eq_false_iff.mpr h1
          simpa [smallscan, h2] using h
      intro j hj hm hb
      cases j with
      | zero => exact (ht ⟨by simpa using hm, by simpa using hb⟩).elim
      | succ j =>
        have e : s+(j+1) = s+1+j := by omega
        rw [e] at hm hb ⊢
        exact ih hh j (by omega) hm hb

private theorem small_join {i s a b : Nat} {bad : List Nat} (ha : SmallSpan i bad s a)
    (hb : SmallSpan i bad (s+a) b) : SmallSpan i bad s (a+b) := by
  intro j hj hm hc
  by_cases h : j < a
  · exact ha j h hm hc
  · have e : s+j = s+a+(j-a) := by omega
    rw [e] at hm hc ⊢
    exact hb (j-a) (by omega) hm hc

private def roundsLen : List (Nat × Nat) → Nat
  | [] => 0
  | (n, _) :: rest => n + roundsLen rest

private def runRounds (i c m : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | p, (n,b,w)::rest => scan i c m b p n w && runRounds i c m (p+2*n) rest

private def residualLen : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (n,_,_)::rest => n + residualLen rest

private theorem rounds_sound {i c m p : Nat} {xs : List (Nat × Nat × Nat)}
    (h : runRounds i c m p xs = true) : Span i c m p (residualLen xs) := by
  induction xs generalizing p with
  | nil => intro j hj; simp [residualLen] at hj
  | cons r rs ih =>
    obtain ⟨len,b,word⟩ := r
    simp only [runRounds, Bool.and_eq_true] at h
    exact span_join (scan_sound h.1) (ih h.2)

private def relevant (bad : List Nat) (s n : Nat) : List Nat :=
  bad.filter (fun m => s ≤ m && m < s+n)

private theorem small_trim {i s n w : Nat} {bad : List Nat}
    (h : smallscan i (relevant bad s n) s n w = true) : SmallSpan i bad s n := by
  intro j hj hm hb
  exact small_sound h j hj hm (fun h => hb (List.mem_filter.mp h).1)

private def smallRounds (i : Nat) (bad : List Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | s, (n,w)::rest => smallscan i (relevant bad s n) s n w && smallRounds i bad (s+n) rest

private theorem small_rounds_sound {i s : Nat} {bad : List Nat} {xs : List (Nat × Nat)}
    (h : smallRounds i bad s xs = true) : SmallSpan i bad s (roundsLen xs) := by
  induction xs generalizing s with
  | nil => intro j hj; simp [roundsLen] at hj
  | cons r rs ih =>
    obtain ⟨len,word⟩ := r
    simp only [smallRounds, Bool.and_eq_true] at h
    exact small_join (small_trim h.1) (ih h.2)

private theorem scale_rp {i p m : Nat} (hodd : p % 2 = 1) (h : RP i m) : RP i (p*p*m) := by
  obtain ⟨x,y,z,hxy,hyz,hs,h⟩ := h
  have hmul (a : Nat) : (p*a)%2 = a%2 := by rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
  refine ⟨p*x,p*y,p*z,Nat.mul_le_mul_left _ hxy,Nat.mul_le_mul_left _ hyz,?_,?_⟩
  · rw [← hs]; ring
  · rw [mul_assoc, hmul, hmul]
    by_cases h0 : i = 0
    · simpa [h0, hmul] using h
    · by_cases h1 : i = 1
      · simpa [h0, h1, hmul] using h
      · simpa [h0, h1, hmul] using h

private def Residual (cutoff n : Nat) : Prop :=
  ∀ p : Nat, p.Prime → p*p ∣ n → n/(p*p) ≤ cutoff

private def Handles (i c m : Nat) : Prop := ∀ p : Nat, p.Prime → p%2 = 1 → c < p*p*m →
    p*p*m ≤ c*c → Residual c (p*p*m) → RP i (p*p*m)

private theorem from_bound {i c m len : Nat} (h : Span i c m 3 len)
    (hb : c*c < (3+2*len)*(3+2*len)*m) : Handles i c m := by
  intro p hp ho hl hn _
  apply span_use h hp ho hl
  by_contra! hle
  have hle' := Nat.mul_le_mul_right m (Nat.mul_le_mul hle hle)
  exact (not_le_of_gt hb) (hle'.trans hn)

private theorem from_cofactor {i c m len q v : Nat} (h : Span i c m 3 len)
    (hq : q.Prime) (he : m = q*q*v) (hb : c < (3+2*len)*(3+2*len)*v) : Handles i c m := by
  intro p hp ho hl _ hn
  apply span_use h hp ho hl
  by_contra! hle
  have hf : p*p*m = (q*q)*(p*p*v) := by rw [he]; ring
  have hr := hn q hq (Dvd.intro (p*p*v) hf.symm)
  rw [Nat.div_eq_of_eq_mul_right (Nat.mul_pos hq.pos hq.pos) hf] at hr
  exact (not_le_of_gt hb) ((Nat.mul_le_mul_right v (Nat.mul_le_mul hle hle)).trans hr)

private def ResidualRow := Nat × Nat × List (Nat × Nat × Nat)

private def boundOK (c m q len : Nat) : Bool :=
  let p := 3+2*len
  if q = 0 then decide (c*c < p*p*m) else
    decide q.Prime && (m % (q*q) == 0) && decide (c < p*p*(m/(q*q)))

private def rowCheck (i c : Nat) (r : ResidualRow) : Bool :=
  runRounds i c r.1 3 r.2.2 && boundOK c r.1 r.2.1 (residualLen r.2.2)

private theorem row_sound {i c : Nat} {r : ResidualRow} (h : rowCheck i c r = true) :
    Handles i c r.1 := by
  obtain ⟨m,q,ws⟩ := r
  change (runRounds i c m 3 ws && boundOK c m q (residualLen ws)) = true at h
  rw [Bool.and_eq_true] at h
  have hw := rounds_sound h.1
  by_cases hq : q = 0
  · apply from_bound hw
    simpa [boundOK, hq] using h.2
  · have hh : q.Prime ∧ m % (q*q) = 0 ∧
        c < (3+2*residualLen ws)*(3+2*residualLen ws)*(m/(q*q)) := by
      simpa [boundOK, hq, Bool.and_eq_true, and_assoc] using h.2
    apply from_cofactor hw hh.1 _ hh.2.2
    exact (by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hh.2.1)])

private theorem rows_sound {i c : Nat} {rows : List ResidualRow}
    (h : rows.all (rowCheck i c) = true) : ∀ m ∈ rows.map Prod.fst, Handles i c m := by
  intro m hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  exact row_sound (List.all_eq_true.mp h r hr)

private theorem handle_append {i c : Nat} {xs ys : List Nat}
    (hx : ∀ m ∈ xs, Handles i c m) (hy : ∀ m ∈ ys, Handles i c m) :
    ∀ m ∈ xs ++ ys, Handles i c m := by
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · exact hx m hm
  · exact hy m hm

private theorem handle_one {i c m : Nat} (h : Handles i c m) :
    ∀ r ∈ [m], Handles i c r := by
  intro r hr
  simpa [List.mem_singleton.mp hr] using h

private theorem handle_nil {i c : Nat} : ∀ m ∈ ([] : List Nat), Handles i c m := by simp

private theorem handle_cons {i c x : Nat} {xs : List Nat} (hx : Handles i c x)
    (hxs : ∀ m ∈ xs, Handles i c m) : ∀ m ∈ x::xs, Handles i c m := by
  intro m hm
  rcases List.mem_cons.mp hm with hm|hm
  · simpa [hm] using hx
  · exact hxs m hm

private theorem solve_case {i c : Nat} {bad : List Nat} (hs : SmallSpan i bad 1 c)
    (hb : ∀ m ∈ bad, Handles i c m) {n : Nat}
    (hn : c < n) (hu : n ≤ c*c) (hm : n%4 = 1 ∨ n%4 = 2) (hf : ¬ Squarefree n)
    (hr : Residual c n) : RP i n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨p,hp,hd⟩ := hf
  let m := n / (p*p)
  have he : n = p*p*m := by
    change n = p*p*(n / (p*p))
    rw [Nat.mul_comm (p*p), Nat.div_mul_cancel hd]
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have hd' : 4 ∣ n := hd
    have hz := Nat.mod_eq_zero_of_dvd hd'
    omega
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have h4 : (p*p)%4 = 1 := by
    have ht : p%4 = 1 ∨ p%4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases ht with ht|ht <;> rw [ht]
  have hnm : n%4 = m%4 := by
    conv_lhs => rw [he, Nat.mul_mod, h4, one_mul, Nat.mod_mod]
  have hmod : modOk m = true := by
    have h : m%4 = 1 ∨ m%4 = 2 := hnm ▸ hm
    rcases h with h|h <;> simp [modOk, h]
  by_cases hbad : m ∈ bad
  · rw [he] at hn hu hr ⊢
    exact hb m hbad p hp ho hn hu hr
  · have hml : m ≤ c := hr p hp hd
    have hmp : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro hm0
      simp [hm0, modOk] at hmod
    have e : 1 + (m-1) = m := by omega
    have hsmall := hs (m-1) (by omega)
    rw [e] at hsmall
    rw [he]
    exact scale_rp ho (hsmall hmod hbad)


private theorem eliminate {i : Fin 3} {n : ℕ} (h : RP i.val n) :
    OMA.S_mo_322271.Rep n (fun x y z => (![x,y,z] : Fin 3 → ℕ) i % 2 = n % 2) := by
  obtain ⟨x,y,z,hxy,hyz,hs,h⟩ := h
  refine ⟨x,y,z,hxy,hyz,by simpa only [pow_two] using hs,?_⟩
  fin_cases i <;> exact h
private def bad0 : List Nat := [1, 5, 6, 13, 14, 17, 25, 29, 30, 37, 42, 45, 46, 49, 57, 65, 70, 77, 85, 86, 93, 113, 118, 121, 126, 133, 138, 141, 142, 154, 157, 158, 185, 190, 193, 197, 214, 229, 230, 237, 262, 265, 270, 277, 282, 333, 334, 353, 358, 366, 373, 378, 418, 422, 429, 457, 485, 497, 502, 541, 565, 574, 577, 606, 617, 618, 669, 694, 718, 753, 793, 813, 837, 865, 877, 878, 910, 942, 997, 1030, 1037, 1038, 1073, 1129, 1178, 1198, 1213, 1297, 1334, 1417, 1453, 1457, 1497, 1537, 1549, 1653, 1717, 1729, 1773, 1870, 1885, 2002, 2077, 2293, 2418, 2437, 2542, 2605, 2657, 3385, 3658, 4349, 4405, 4678, 4953, 5317, 5538, 5713, 6490, 7386, 7534, 12721, 13513, 14617]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_0 : Span 0 14617 1 3 1024 := rounds_sound (xs := [(128,128,0x213a14148e48c02616ee25508ff7e2585139556d2540c6891120a98df1260e848d6b95a),
    (128,256,0x3298e695c3d1344fd54403c8f84d8d20879099088720fd1551c8ff2a72a40e16211da0d40c627a5713630c51d45443f31c10c31b60980c10b430318a21a18915e),
    (128,256,0x233893b049cd158a2809309894d150a6508b94a2108918911290f1212799f1ff8c6ea27e6483fc3a8ce8f91ed9b20cd150115210c3dc9248487b60bc93f240),
    (128,512,0x2202514096859085493d2d890906284f1184165c60c4c21e303268a1d42a61510a81590fc483a3293f172190b78e4b784a4524fcba9bcd8a7944801e04a2e68d),
    (128,512,0x17a54092d1a581867ed4388f628430c296103090971b295c0c661804fd0487fb1dcfd454a7f92e80c02fd21f23529685c4bd4cf345217692085d6),
    (128,1024,0x1264fc6371c441b4348b78c053c51a06cd2021e0d90360f31402655887743038c0aaf8ff63e88e737c46c106291d23e2721f24636072c1c98722511280e0ca2f46648ff),
    (128,512,0x39565b73cad2fc64424a9bacb5a487c3a878ca016f2bb86087a70581a992ff7da2a13f8555a50cd27501f6998c7ecb40660c1497995036e8ba58f541dbc21b6),
    (128,512,0x35453877e5267280c93f228ff38ea0864c43cba43de64ffb94bd5e733184ba81e72285eb5bd01be3f16a8087a9727e9813e8addb6643f2fe1e0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_1024 : Span 0 14617 1 2051 1024 := rounds_sound (xs := [(128,1024,0xd831e0af83fa5459ac4fc20a75d0a537f06b842a2551bda6a0d16a109842010390c43c1fa5a08fad0e7eb9d8851199e4c490f0810832de3990f120c84911e8201),
    (128,1024,0x6009263a316f13e86927e7690f2c09f95e5bc7ed1fb141060ceb1a138c4e16b44ba1ff02a04354d20f94fad11c28a20f63fc4ca23559b27e3351ee43ce415ac5101),
    (128,1024,0x7fdc9a421b42123e5d5190e37d334e5a2af4328854261151d3d9051e59dd894148484365481f27e123047428c8423fc96320c42441b282431b1c240306ad77),
    (128,1024,0x2735fb60a3fe4f1cf1c8cf93e4bc2129e4f8ff099c513de67a0ac8379ff5a087221f00ddb2a3953dd47388e485ef17b42a4bc8812babe93c5451510877),
    (128,2048,0xa801b66244b782872fa8c634acbad363426fc533b94a28643cb80aac937881e10a0810b15aaeaf0b7c4421e4fe837abf04843c8421a7a11c25c1c13a08d9),
    (128,2048,0x5342ba42e90f1a267c8d099b37e0a8898b82a105405446372a07947a64bc04b105d30ba217357a23f398e09887914a29741ee82e0a582de1ed0660ff0b74835c88e8930),
    (128,2048,0xb295f917a168409c9f8ea90556a3487b782fe1844ae402b42a0a206a56892010c0a1810109bf324c0aa08891f5b64fc6a9956d70e46e443f13f39025a443f10f),
    (128,1024,0x16010b51f55482ce027e1684f8976a10867c631fe5c68c7c50b96c73cf0518ea19b4a44634180c78c6015d0c5b00b13f0b12108816096a28569b684099f)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_2048 : Span 0 14617 1 4099 1024 := rounds_sound (xs := [(128,2048,0x1502ef603424e32de22887c5e71ce80b9016d1c41362f4da9ea8ff11480b66e00c7730cd62f417761da07c24bcb748a4710e4fc7a6aa021f11c816a9817),
    (128,2048,0x50522828efa0d62234cf8ac470c22ac87959b15724f857a13f15669f856ab86827e23760513f4467fc46d11e405e288969d40fc618221a2816e138d),
    (128,2048,0x3da458a8ae3fe94b65e10f0db4c31c184ba37cbf4a44479ea1c23e871c129ff060ebb683590f2bf21b0d038d2e1fe3ada783042eee0be84850c61),
    (128,2048,0x133a064ea2cc7b3c53e87d087d132459526acff8cf34be97c18d070125e5fc4b20f927e5ac45a1b3337e0c365210f0df2720f794d10dea4b0ff8f810de024cb78b2d5efce40d2f09c51),
    (128,2048,0x1aac0ce0a5102b39e67a61c99f0e43fc9c1d37222908e88394b304336a0ccc3920d219d842ded1ab831d2883fca993f),
    (128,2048,0x35134ea7d030876117ce0c49f9e4a0eb657ccf834717b510405e90d850ea61d45a12ef20b40d10a690f1ac4fc4e502f2de9fc9f89c406824ecafd192de1d10d0da2e1),
    (128,2048,0x1f2b2d624388f87944b420d8c84b4f48c827cff835a3f643cd2768a9363b2907fa43abe267c6090f935acdf49049c8b51057ed794bc228823020198ff3582714c8f219e91b6027ea251ab56),
    (128,2048,0x3ba2fdd45bd7597f2a00ba89f9bc93f668a07fa3d27a8eb1c1ce095f25e0cca7a9a33e1eb43c93f47267d54bae26794e495d4e89233fe1e685110f)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_3072 : Span 0 14617 1 6147 1024 := rounds_sound (xs := [(128,4096,0xfd40fd22ae82f4214a97c1f915253783f02e99ef25e7474c2f71fe151a1cfc151451a4fc39c80e047754fc044b46221c45e44b28f084458878a89ff5afc2b5e07ca174103771151),
    (128,4096,0xad4a82841da826b419e23014300823a6fcc1801fc878df219688c798f5767792b675380481323300116b7654744d44e06),
    (128,2048,0x1074bdca7ac972eee3b5778d22de0e74bb10f074e3488787e45eb149fca12dea9c878d2348e5bd4409a73073691b057203a150a58bb440d6b02de57c7f9a4c3062e7115008810),
    (128,2048,0x6b119de47f0e794195047fc4212f2faa2144d80a22007243dc8d0b121e20c9f8f4110907e186aaeb7910862c501d8bccb1e6a0eaa6bb9781),
    (128,4096,0xfb1c9e47f9d40ff22e31832de16867d46a83e47f86d20970b3d9bf08439e95a7fe2525517475514c064b04f2400f0878cd89cb791a1c0f8ff3f0b),
    (128,4096,0x2b2708ab3a2908a80fb57ec125bc22848dc40e4bfc36b06f0844e8a51bf20c2deb6443c6264bd289fd0620b789914f0fc29e712ecf149bae4ca4fc7b0878a4d07e193e285bb91f13f0b743384),
    (128,4096,0x2a0b3cee8b78f4a9f337d1037152a08b27e42abbc7e0f78713c0fa3f48c210232f8a0e1d24cb6307300d137a34a16b4423c1563a03b27e175426a67c37c8792393f26d1),
    (128,4096,0x67535e612f0c26fc0cd37a3a60ab90f2a3b306930545e7682d14a354817a67c55802384e1ec0fb60ec4228ffa68a38d10f180803f303f21cad)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_4096 : Span 0 14617 1 8195 1024 := rounds_sound (xs := [(128,4096,0x63f3be516892b4d5c46a247c0fc7fb8d11f4ad21ecb4ec3443d5649f9f202ca58d8093cb04800fb0c12ba3eabbe211268a0caa78060682021d996f0c0a36330c07),
    (128,4096,0x24eed625fc1cc02d87a8240f7849b04988a410f200a18f703f25f398cfc96d98c14638424a8105e4de8635024920cea8f8e79e610f18ca0c37b521),
    (128,4096,0x693103c3be085564073d0bc9f82148a6b27fb903a8b351b320f95d1094d1e350ee33eafe02cac1dee1264bc4450a29c109084d1f90a082118c893f093d04202df7),
    (128,4096,0xe64e1927fc10e8714ff90811f43e33e3d811a077c66d43195f8d86b6a91f03a45f0168bc3cc03249f8f48ff19831e19243c6b909a855919d05c32688f10cbccf9f7a0b40ff9297),
    (128,4096,0x1339ce8c9f82096f322d099d28633e69ce23630085bc68519b08fa7a99e851ab9372004c987b7021e9e62ef0f6b54f40f52de2334199a4263fc8908799e08662109211189cb93f2dcd),
    (128,4096,0x24040bbca071cf1fa403f3be5ddaab497dba8dfa1794f74125e8d5460a25bee45c308c6a66e19f408a619ee56825d08baa5bc2692fb487a6e96f),
    (128,2048,0x6cda6b487f54122dea5c9fa0021ec45d7bbb6ed6ae475d0afac1721f110e3b94f57f42707fb96183c9214ffb5d69e8cf422d8fc52408d7444e2c2320864fc1a2ef),
    (128,4096,0x13634392e24d624caf6ce1a4a3d7a48784fd04fc980091ed8b122f0d5a29d60d572042de1aa8ca24bd41281148784f69b48b5a28ed209191f)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_5120 : Span 0 14617 1 10243 1024 := rounds_sound (xs := [(128,4096,0x828bb322f185d37b27e64c8090c39c6090ac9284ce43c62090113867c72cf7b3c0ff71a35e24aafcbb10278e7823d132508110f2c021e246cbc27c9f84e9ff1ca1127160f0),
    (128,2048,0x108c14643c24690801b643cb696f3a92b75c6dd18930922db0083a29fa146211c87ada2de9b771210f258212286aaef61e8bcdc80a2891882885ea8ff),
    (128,4096,0x31f60948992afe2f4879b015f04a121a117129f1045fc42a93158a9d0948036cffca5b8b8698693f7fea4fdd18ca12fd23da1ecd1ec10497),
    (128,4096,0x78142895f825809a988699f2202de4f8d7c2989f82551d290f19240a716f61537c17345e6485bcc90879c5318a9af2db39f6c24bc29a842cbf95e3ab0a1f3217),
    (128,4096,0x3edd28092f918b5d92fe2703fc93d012e89355f8fd8a5fb9d816f51f56ed21f4d6c3c473c5e44890879a439b7f141189b38fc5025a90698f46b92f1536cb),
    (128,4096,0x1fc8c7855d0258ff20115301704a0ab062846f682541546326645bc10e421e1c9a098934a63cbed00fd5797d2c8d9ef),
    (128,4096,0x3ae834225b205b08bc135d06087eb68dcf20c1531c90f6bc135de0e721e900246246b8e912a1ce809a222ba5e8627a264209f0d524abcb4cd7dd6191712f0abe58f7),
    (128,4096,0x11d38273981688d6c0e88273170a08d01c8d2479ff4b7726127e1d54232e61ce750a15d259bb15ec15c093c2e2e6078c7c130879f71ff0ab3de22c7fc39ce797d1ff234d)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_6144 : Span 0 14617 1 12291 1024 := rounds_sound (xs := [(128,4096,0xe7021626a174b3421db423a2ffc53c3b5013c46a68c6216e0012cc785850c5210868d409501858260b96f189b144c48ca3f957e92a2d444fcb8c878ee19f),
    (128,4096,0x1b7e8bc784824c849faa310a48a688ff3e429ead0809f442c8810e1624bd645dde88fc96f2fe10f402b3e09a4ff150995cbfcc540277235c8c60ffc08726a32d90),
    (128,4096,0xf909f891bf26129c1ff04e29e966ebeba4d8487fbacb7e7c0916972f139a2f28831921a6327e6c667c80b452e94551efcff94319f1b07324a05045ac12e1114a22463),
    (128,8192,0x20a365808541cefa636f7340e06d9ca38e90623e34f71a728f07990f028a8db1c3da43c0a2819523e3db50289814451b810746802adf0a693f02715f21da1f),
    (128,8192,0x1014817080f627e50131e0f621e45949e051d2b60c4f0466e20f6405bda179d1cda4d227e325705b8af48cf8c93816a67d6fe6fc7c488ff72a3a5f),
    (128,4096,0x1f34883cbc544248be73c87943d1f2512dc9ce13fb53437e4431a25ada3674d4a15540ab8de534837b42542c0d642043c7d4df89490f1bc6498e12993084),
    (128,4096,0xff38ac96f8b421e74efce09fe85848c51771d91491bb8c4f65cc9fce0492fa1801f883ac5b0f19f4be74440a24fecf48f85d48965ccfc05d0371894e2ef),
    (128,4096,0x34e33263fcec102f54152469887900db142208bb7e12f957a05462a6305454ffa05441a423e0a7a09e73c70ccfa0590f)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_1_7168 : Span 0 14617 1 14339 140 := rounds_sound (xs := [(128,8192,0x541fe81f502abb16a0260bbce23c8a42de15f25e40e30d52a154f7857c4834e0ffa90c0b01924dea6aaa70690144cfc4048794acc9fe67c52ce4084be0bd1fe21e27e67b27e4b8d),
    (12,1,0x0)]) (by decide +kernel)
private theorem h0_1 : ∀ r ∈ [1], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 1 3 7308 from (span_join (span_join (span_join r0_1_0 r0_1_1024) (span_join r0_1_2048 r0_1_3072)) (span_join (span_join r0_1_4096 r0_1_5120) (span_join r0_1_6144 r0_1_7168)))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_5_0 : Span 0 14617 5 3 1024 := rounds_sound (xs := [(128,256,0x3c0452aa40a32380321412e49152132b25106e35210718017830922313b75214b51f02b12c01232222f10602421070a02f11800a01a02350512b1),
    (128,512,0x4629d3a00a3c4506180178bd412641f0648041570878025844c53c4c03259a0056c2ff0358c24440e21346033446eab400388449c26643178ac857c23302011f40ba4050),
    (128,1024,0x227089403f27f8c2182e951311a411401d4822249d41e650854002bc4d650dc58b03bc8be406800921b80161560033051819a41b8451025087173788bb264c52762f851d3),
    (128,1024,0x97471ca30495636f45c3717826b055c65d42d412328c56070598c3709c02291978042518c1539404d3315ed02422dcd4519255d104154fc29d81bd12289db1),
    (128,1024,0x269362c65f1681d4212c000d2654339344c5540b70c89676c65f157ca0706a0259014054813308148a0a005147557700d49b307909085b10c7c04fc1a04),
    (128,2048,0x40c8308ca04240469856801c07340a2581bd191815dca944461811405c881248f591fe378006a80019039224a6238c8e8257005a00709f102ce171c8fb557780cb1),
    (128,2048,0x59627f4ab9029f44e009380dc097251ea2cc149b04f11398269505609dd21902d64cff008a60184420855914f17da6f8d0adb8ae20c90fbc445109c0258639917729e03),
    (128,2048,0x3c0d838a2427a8091489a939c01223054ece486b193424290d5153013922b6c19caa4a20b6842503d0d8b029c88cd8d41006047c0944d572ac43)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_5_1024 : Span 0 14617 5 2051 1024 := rounds_sound (xs := [(128,2048,0x1932a8aba5113805102982750ad508c514e21b9467a0ecc539003f44ff90117a68783ac4b2cf432aa4514de9a01b84cca9d80c498cb12be150468699de1),
    (128,2048,0x28e230206a45a601b455862af428d02ea26a41b465f90e1d0c2e8330a121e923aa8b66d32980c1262299c95e41c835de42429066a8532096b0f463280595),
    (128,4096,0x12692ee00b5905c201188eb03a0008d181b101c904788288ff8564726020e049c619711dc20b40668860b155a982a325e037223840452014c32b6241a03e330e5468634601),
    (128,4096,0x8279353753050053019033108522d1225091608c3141a0488100d290f07905258851454f4144844f508750433438913ed31b815e6149a169534fe2),
    (128,4096,0x64100c51500365400321a1452c313ce0046137a03fc58439940129555dc06684171284e0229125523e8054248631396328144ab0052151301f710e20),
    (128,4096,0xc6c35d5a61171932b5229c29d6170f100950d144b442ad14f1489f111817c11226659b46521012351506d8b2e1202070fa39a416725344537583d904811819b1135),
    (128,4096,0x14679d300b915aa159929d9485c1b8501810299835216d693bb078605f86518208c070f1235162d0260c442178f524211c742a302c1330415d84b0f0),
    (128,4096,0xa70108325c4079a70d2045e2187496a1335a24a543b24e93707235b4901137f0349266304295a69393810c888b110b270a658cb05a9084d18f536ed232362513)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_5_2048 : Span 0 14617 5 4099 1024 := rounds_sound (xs := [(128,4096,0x3c81a21108874b6017103b700b8529f402244d7505228076131594c00e206b61c62111f7213275d8bfd0585b57123fb040828e3119008d0078d3a8c6),
    (128,4096,0x7451a91d2503273019003c02ce1acd5628a8a937f31a163c8315e65bfa517577a53b3434851469c6054c86032427da030418244297254b90cc2),
    (128,4096,0x23817647e1f845320e07ae6398845285be710c30e633270065c1aebb98498ed318101f220eb02a907020e3d39e213b70d4b11c231472aac1),
    (128,4096,0x66247283eb016c0668f2238715d08b11b04628762053eac08e31f67103300a8210431734355178812d537ad018b144708d0005a09761dc0126843111208306c3a0a5aeb0),
    (128,4096,0x23e0027215021f71cc415e04970755f3910804435981bce19bf8fcd034358fd093751db1148267561ac707700fc2),
    (128,8192,0x5c86f9147dc8a2f98886821211dad1a608c2a621c06de9a7a497c3e41b98202f1691d85084582041a0539aabc405b02fc833070a820c7fc309405b419178d41430596),
    (128,8192,0x7990233c0996416115a10ad00114427634759b3d2c14c8292122c4134402030836c010e194fc416c2ab808408839c227e2d75087288ab45698606415a108af48ab065c6144f88d850b428bdb0),
    (128,8192,0x186390708d2194b200dc0348299a88f8300e01d6885018692cf84b2af022118793d1d553045e2043188d004b2e00071499822105d400b544)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_5_3072 : Span 0 14617 5 6147 195 := rounds_sound (xs := [(128,8192,0x23f28bd08a8cc88f56db1c180ce2e0a5521e19733ac02bfcc2fc414811721919c900eac9e3883aa9d606c8269f00d99b7b400724b4095259946c47b0a0ff042dcb3c1850e2c350),
    (67,8192,0x1a8e0065036b0cd30027e11cb108c09fe8cda62b421)]) (by decide +kernel)
private theorem h0_5 : ∀ r ∈ [5], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 5 3 3267 from (span_join (span_join r0_5_0 r0_5_1024) (span_join r0_5_2048 r0_5_3072))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_6_0 : Span 0 14617 6 3 1024 := rounds_sound (xs := [(128,256,0x6729b2ca8a23ba0d98b05b00b739389509e0bc0a28c85a08818b62ae2960af89d89689388189811f2d13314e71b51112c10510f12a51410910511e1111),
    (128,512,0x210271146b9685862455273aac6eca441228a704e2f1451d8b0967421414f886864c27b55c89445f6a3c1422a7dc462ad171a8f0484a451108b7949429614ca87857a25c5),
    (128,1024,0x8eaa0ba610b2b619bb83608d8fa253acc8b03bc7e2978840a1aa81225c88d625a58df62a0a2e25511f6994c8135c53a159c42112f447717b85d0101841e1171495109042c7),
    (128,1024,0x51c2bb093c39c08e82bb09fe2062b522fc08b8b1bada029b8ace2048a7421adcf2a4c899647cb013cdc9b12ac47a13855745415c5310145a9537947119816367),
    (128,1024,0x36109c6e45ac45c5b94860d10fdc06104870616805d918ac5e511684f01f3151f7562d5214d54b652cc4a41b7ef5a527c78c572c5e911a052c71b04725),
    (128,2048,0x5add53281153b4e75165f8a3413e5a1f45c4ac1a1124e12c4610b2912be22ddcf18986153a2385e23085310be2271c5d097c531cede1cdceaf05174a5a055408d71),
    (128,2048,0x8c8261848c8b3c586aa22940b894a726e21f4542bdbd115ce35056509761088353941e0acc5100e8344f2abbc71e6ec21d6089b015aca121d9489be73ac26cc651a9d91),
    (128,2048,0xc4455dd9c1b57428ac575a92e593aee59c08a823718629b14ca2941105ea78d5b1adfa169ae0f04d3897a526a3255689a86c185c27e84b10bfc1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_6_1024 : Span 0 14617 6 2051 1024 := rounds_sound (xs := [(128,2048,0x42275c424bc5275f0a50b2b85573b8a4215dcab955f90b3310e820e45540d7210582a1d6c108601e6a32445b138ed522e21edf3f29d010d2e25aedd292b1),
    (128,2048,0x10292570b8a7ac7928bf21d003b8d410b8f912d623a9660aa6c134022f45d3889f23eff9506093516a0bd414bd39d615b6ba544fd0967124c2d984bb0aeed),
    (128,4096,0xd213fbb279d2bd72b113a513e952e8145019215153533e51e5105a1762b0f250c814a7142e18a85198101e188db0d5105417fb52cd5182764e13d4136610a4120d14cd1),
    (128,4096,0x4855414121872b452e21051787e120a521c152d10d4725d175054321233500c50301017515e1051128755c9170a52e15443185b1290101a107b588d1),
    (128,4096,0xac814a7797b54ce1ac45176126c51c45056742b535a105f180c17261111104a145972a2b407196e5237502d10a11360182e503c1455504a50fb589c1),
    (128,4096,0xb6a521b560e124812e752c11be2539815c916775443117d1a4110cc145b5219523415d87689748212645b4c51cd1a08759a57cb10ab5479d05418cf14e3732913155),
    (128,4096,0xc728eb096308d32a4f096da94bb8f708888c3a8bb809da2974081b0bb1081791f9cf5b0d12c9741012c0157056aa51dfb7e8118c127f141a12dc50081),
    (128,4096,0x22f394e887c8b53b8c28ad891f045709e1a0250a4129a108db02652855138506553b715575a141543525456ec51dd5624576515eb15ea118f109f1326b1bc10651)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_6_2048 : Span 0 14617 6 4099 935 := rounds_sound (xs := [(128,4096,0xc021084d09915c112dc54501368b2d017d9162959bfb03b138150c2152d12697365d1e912ee546ed0331459d6ea14c15dc55161b0d473ed104117f21),
    (128,4096,0x2197ebcb710f858a8187255ca52cd11f814bf14ca153310441822501216f9b3e97c1550cc561a1efa516112671ca8138f50787875125114d61),
    (128,4096,0x36618ed51b31b667ccf123d744a78c0b07db4a71c1453111030db631e2a7084520711a9101e122857c750271725150f13061c261eae5c2a1),
    (128,8192,0x6602ab944ffc257c5043b99bd4b08a21027e65773e5881b843e82de057f5594a95e2aa987113188e055380230c1470a83a89fb8b547d2207118492b529401e289710b0d9d89c9c625ed5),
    (128,8192,0x21d44eace35d13a189be145802215158209050490aa464126fa96114528a704189cd93e1468f630e5085b95a84aa2a1c41),
    (128,8192,0x1724524621d010030a01dd366328654198c815c63cec5713450842852e8aa52573c88495c49d65bad0e50b3cc4a48a60575160940446062308d22809de84d06a9b37),
    (128,8192,0x6b89fa6cd12e021150208324432a2fb9115aab7644046227f121708eb44c8eae3c105809af05326e86113d9083204eb830a153de08cc042eca225102ca9a19c418284f52b82a9c5ce5623e17),
    (39,4096,0x716b41a52e15ef9797157261)]) (by decide +kernel)
private theorem h0_6 : ∀ r ∈ [6], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 6 3 2983 from (span_join r0_6_0 (span_join r0_6_1024 r0_6_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_13_0 : Span 0 14617 13 3 1024 := rounds_sound (xs := [(128,512,0x9f8c590dec2812388fc190877122b95d46c69c10789251588857030a04c2ee6e12e821006c266015293043063330f494d09e22d11e205043425a10f012102ae42305888501b4093),
    (128,1024,0x71422f12c412006b44422779dad12c523e1445475477c5d5122054d453413615b458375990f91618c39413897213b043442c40b81451cbb41d48eda270c0f021c0bd12d905b1114c0b1),
    (128,1024,0xa808643729a5a2ea51fa8f183f42960acc9339b3086cbb26f9f88ba003a57c082541404e0c94288a06c3639c3f51a6b343116b4e92788f684d89a411790f64d0183414d6e1),
    (128,2048,0x1b542ca8d2c1ac0a0340ff4e64488cacf79762ea683c231e003420cc9010c051360e03856fa11a51140fc3919216e148488e9872226727eac455f211d3792212115aba764),
    (128,2048,0x16844c5a1ca42a64a7911115ca0762a34468020181a942204cea251c4b82f5fd47c8d58a3b68b1ccdcd8b7938225d025138771a76f165476a1f644f3237452789951),
    (128,2048,0xd0b03c21ad1a70e0d8f82092b111285ea4780a1d7e109819109890f13a433690db02e5127e264450802fa062e29019da8b391ada252903b8c8007cfa0a91d088750),
    (128,4096,0x2371092405828c904a1045b8575d00fc0d150a789f8ed88a6213c22cb8868220c90f18cb63f155b175930da456247c5c22842df11e0a7d11435058b164247744275d1536438945031da1),
    (128,4096,0x4ba104e0027b2d1128803844696d9a3719e107b427f35ac78b1158e062a75a3062b16b4312b7339191e1686493c17b6d50741ce426428c794b91438b0fc5)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_13_1024 : Span 0 14617 13 2051 1002 := rounds_sound (xs := [(128,4096,0x8f84eb919b048f6ac124720d578ca38d3cd265c6a6c2492e471d4e8a9407f8cc24ec081b0b208872214e8888a1444c4408c6082c24f90b0f09c982823055e39b96f5624),
    (128,4096,0x18c0da40979b639420bd69a6510fb5e16ee1591419e19c03c2346a815011576415f13fd1881439c10131b34000b13544b3f18b2717248e3106146ba420431b67599a1290),
    (128,4096,0x7ff4777290cbb6d1d263326179319eaac334c7e485e4a29236014cd1450202144c533c54bc7184719a235dc06db1216114d04ad296615a0a73c4c6b11d510cfa856d0944),
    (128,4096,0xd554cd53b73635810120dedaaa2420a0477a9ba1e37357cd6c7466f016e1e2647a1265a354844e618dd1570a22f151142f912154813428a41531a9bb),
    (128,4096,0x145026123fe93c472aa76007392c5dfe2a5cb1cc2547a61471256109051f945e248fabe1e6d08e621f0a6f60887296e0115cbe80fa58969a0de16f8f7405b1),
    (128,8192,0x117ad05e2105d053c2be2424d20e4500e4e4a1007e287c350e683cf1088a3289d4908a6640061408dc3822c6212a50a77d0ce6252811a2a1f5d09960232a1fe0b60ce1492ea03),
    (128,8192,0x1567a74510948274d15066f3d134c9bc6083c2249558ee01b891ab6324e137e21b251c0a228246f33afe84ce42d448109d923dc2582c51a1fc0a439cff220d11),
    (106,8192,0x6e29814043f66fc7ae8c9143181a7344aea86ab905a10f57db1b5915a6239642ff0b29701e025284268cc1cc879b7a952e240d755392ea5066790821)]) (by decide +kernel)
private theorem h0_13 : ∀ r ∈ [13], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 13 3 2026 from (span_join r0_13_0 r0_13_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_14_0 : Span 0 14617 14 3 1024 := rounds_sound (xs := [(128,512,0x8c08205f8a1738208a059ea9f119089046c221379986c4ac60932a8874cd022111808a953424d14d084c46c240122c94c424628107884c42e628107087046a62810a08a040a2093),
    (128,512,0xd0235304182cd146211dc0c2445026039d8f685d878a51209dc5342321190a2c49c6053172a6846a72031109b843a6563260b84d5221318909acc8025c172d99943634a1),
    (128,1024,0x169563c4663464d811252d5f3a4c61833d4447116c6f310ccd1c39b944c11914bd153847e5110cf634b05d9303862432dc56795c0db8113040114b053d3528c5512e8d7e5),
    (128,2048,0x603094e5588f630c8aa2463e8a2110f2a73065a084014626410cbca8fd11192af04bf9be811762068c041a2f145ea548c4f885630b525745021939171820a05b50bf11),
    (128,2048,0x9d4592494e15e4328541788d316fe257ce5d082815e42d0d4b81b99504422d04919982330b34886539809340664255790abb11bc21c14e4ab7d377ca5ac51809e21),
    (128,2048,0xade6c58cd1364824244e29e86be362978c451bd156ca2d1c4c089c010ac62c6461a83c340c25b8c3408f9354e2acc40a2b4f553e22d0d4a196c14383344d3788863),
    (128,4096,0x12f1c0108820a21581588e81c5809de199e18901a0d0982580788ae8be2882588599bbb081a9a9b19372a8819201867a8ab8c0808af89ec88e6096a93f1529406148b112f305a117c3),
    (128,4096,0x37d30671820119fb157d16c1434311812de10bd5437127e309f12de1695101612df502252e4158d13b9320337c5176f5224319011121314300b349a32521)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_14_1024 : Span 0 14617 14 2051 928 := rounds_sound (xs := [(128,4096,0x649103339a05218399653b0112c91e25b2211af36dab1d518f712d6363a10ca5262118017a217f5546b3085119352bc12e89238178b5a0f12cc3072902b1a4a93405),
    (128,4096,0x6b36b31cd83c8518ee31971514b1ee3351b2403325111d1104108d156312b6175310bf307816e4178b13513214131f132d10131598516230d31b1e35fa50cf52531),
    (128,4096,0x5eccc7a9331aab09700e28299c08f79a8a8a4f8a2109f408dd084818cb0b61082e98b908660c64dc522b5aa82289178dc211f7305ca713963428107715fb11dd339615a11),
    (128,4096,0xc314b4126114e09109133c304d120d1238117035ef163455969e5b923f15a3107c16a41155d767194b90f5149615265c1b196338d412a29e05114a1),
    (128,4096,0xdd0329e162d1270d43f593658f113233b373bf31591363233b71116176651e9188911121ca71e40316b595a1b9e12c730401f8a336234c01aaa1f74d),
    (128,8192,0xbd114b99f88c5e320149020c892d506423b932a5c8d44cde62a4210468a81263ac6a09137988b264946640794a5889986222216c11064b2e54c18640231c8597bc456c276a1),
    (128,8192,0x1d51061c8854cb5c227614c94811c608c60ca56038a6805f76a939325d08b3c451061d5104d089105c0a2258b2b2d8fd854c8a0b713dd8ff49188e2350eea34d3),
    (32,4096,0x1e5887b1cd3085f0e7a8ffd3b52de1)]) (by decide +kernel)
private theorem h0_14 : ∀ r ∈ [14], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 14 3 1952 from (span_join r0_14_0 r0_14_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_17_0 : Span 0 14617 17 3 1024 := rounds_sound (xs := [(128,512,0x152071814905231721f115867c113449945419a23d1182bb89b283636e09184b402c11682610ac2b202921cd0ea00c024807001a40531e88548ba41821d98b405821310880510560160),
    (128,1024,0x464c6f2234e98180554c05ecd6839a8858419811f024c98c38c59f626c092c043c50a2684097159402650c440c068c480246c12712641a0240c9a124c88f3026405553b058513188b83),
    (128,1024,0x36e0b1024654858b526a51f4123903d1cb871019089a70290acb19a42433275212392043e0981035045c82b057018327c81dc715c11001584072798ad85370675366147b2),
    (128,2048,0x67421f40132bf1118844ac69d022116e8288d44a923e293a60cc9b900fa05148cec284222a28c23144cf9049862e003a425e900934de028487981a904f24035232302b0),
    (128,2048,0xd259330e2709c8195c0841e1623ea48845040921166c0f409330864506a0ee00f900d2002b657841131d517464ec082415d440de75601ad11a70318758c45f91480),
    (128,2048,0x169c10b1432341e1c8c0c61bd31c161524a078dfb30666d49437967a022e5b3c206a4251b062cec80281f410388e5c41e88aa060a50c272490a50c9e266155795934),
    (128,4096,0x6c817150743273f67bc09a520873745359612b900bb28cf461c174c0242a67864a611f20390059c275f07fd081537de253f20a121c007a3367316358452120a027e065f12bf41083),
    (128,4096,0x12923c1374815a511f0690a60131a5620fb203216aa128b882e345f323a61c5053401be200934a600e321a10a37628a418770a500d041292954019939947)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_17_1024 : Span 0 14617 17 2051 748 := rounds_sound (xs := [(128,4096,0x2f835b10211133605b6028c276500e30c3e1c1d15f0107d468a275d1aa422481a4e424f2b5d12d41c0923b731a3126a0456011a2b8e01ee7128201c01290650710a2),
    (128,4096,0xe56156e41ea555f11a904961c6006df246533ab2770238382771363219d026040da4ba456ad61e92503073f198a2d33263f30f30a77613e527c645826bc137c01162),
    (128,4096,0x54d9cd38d709dee93c68326accb886304300845c418856f00c88962014902b69a058ff66866380bde056101a102d118040a06131167ce02312772137b2c4831e0b9ea03b73),
    (128,8192,0x13f44ec013ad904b01a1a61cd114428d44d122a10720f6823d6a0ea8e82218094228471e246700b60a7b81dfec98727e422dc148c4024c26238144408cac2201),
    (128,8192,0x14f0005611d791f5440ae0ab902d20ad60c3b0423123c7c009885626fa708098b1b90a9ca2e120751347182f807ef644582a001d58658d110b805545426e6680),
    (108,8192,0x3e4c18ee73f2258c24358d324202846f928bf85e2671dd051004e15c6e4077d285b019940186cff59881092f51404a6b844460426cc6862c4a1)]) (by decide +kernel)
private theorem h0_17 : ∀ r ∈ [17], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 17 3 1772 from (span_join r0_17_0 r0_17_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_25 : ∀ m ∈ [25], Handles 0 14617 m :=
  rows_sound (rows := [(25,5,[(59,256,0x1e2da0ff0f62370e76613ca55a1f41e20b76353241b13844541710a11472d31e0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_29_0 : Span 0 14617 29 3 1024 := rounds_sound (xs := [(128,512,0x5f872292320d0e106e203400b9274d7c4e8374104447267b34800e55be63f30aa830c526cb10ac0e844a2cc01b01604fc07611c083906a27f204095cc1202700b008583a82510f005085c6201),
    (128,1024,0x31c2831414d0a7de888d608234615ecdbb1a2491a0320452130c824304e09620f44b80180c44539c2418aa088f176089a332cdd313c6058020046f21c00d0400405c123cca4505400d6),
    (128,2048,0xd6d4800d71393045446308051040a25084a30135b2ca656c236981359d081f4ce6395710d702e480408f930d24cb0c950994160c4a58495a31e64040c854368030054b0118cb101116),
    (128,2048,0x34839c02e820b17141032887148020661c0467c88ad01a4741c89b88b3142420740da886e424a224029f08cb30644b70d2f8bd3449662144c018b734e0c8500ca81370),
    (128,4096,0xb613410537c00e6226014b118741df584a12e906d526522205406f335301e300621361210d14890180001505cd2728163d326e3184518c002324f20430368a214211a120111),
    (128,4096,0xa6045503341174383c30f164a9601c3267625f16be40cc0390369711ee6255615030ca32e696005351250603da41bb586b201425d812a75026041c10a8b74213d1327129673),
    (128,4096,0x8c100e903f4129b11061750605e460000ae077837e524dd3a6809bf226643a534f34b7926201ad433c601c605c970a5038813c5252110a234e5e2d1713f3706167410ad14c230fc6),
    (128,4096,0x36b160334a432d024e03b4331d5191881bb158d42f9017a0599105e3292353b41a158aa429303d9142922cc46b2912a13d20cc747d3152c922360330595a)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_29_1024 : Span 0 14617 29 2051 332 := rounds_sound (xs := [(128,4096,0x3f31405026ba8e989e1abf79893000307ed1aff8957841e8531418295f71e7f6000e96e81615721613670148a311168d72015513a321ad7f320880077129a0547564e0),
    (128,8192,0x76e3187b0fa5d4a4252201b7983a44222aae882840998000386541929a8989c1114abab12f2822dc544125b7328610058c9ec500d458f98f68487600cd306f98b7012f129d74),
    (76,4096,0xb436433133006960cb038b111b114e90a53055b2e406ca901902b38176222093aa812721173563e12ba3)]) (by decide +kernel)
private theorem h0_29 : ∀ r ∈ [29], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 29 3 1356 from (span_join r0_29_0 r0_29_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_30_0 : Span 0 14617 30 3 1024 := rounds_sound (xs := [(128,512,0x4b850826952408e447220c7790bc8466e02102a8605f8ef8707a906cdc31674fa8d547c26076288384e4218152096440aaa5b0c0a1c424a2950d38e149026052a589c43622f71788194362111),
    (128,1024,0x6f977775304ed771d6f010f04891445c0957c451359cc41b17a143975f2c3b57d06eb10a54d753e46a5108547a105147d14995d019a748711644d55046d1672e45e212595b510a54815),
    (128,2048,0xb705ac8d2a72d42082da3a90b11262d5d4c9095e148c2dddd630cfd76e5622465e08a1504ca195ca1b83050362459494897713aca4a5c070af014a8a90d58738ad504e203d4ad88c97),
    (128,2048,0xf0a23b6cda8b0613e4b502c1b2aed55e02e9c45b398251a2a21c7828d1b15f420b542c88a5b1e42bc543a8c7d10a6b0704a6385a504ca5916a96ddc1618a348447ab591),
    (128,2048,0x2ee3185cc409837294a95c5b2a86e117a2b11432ba6d73aca21962b2ef61d80f5514a38886b0c0ed21410a98879183711d73e8ab23f459c4da893115c33bd504a84b1),
    (128,4096,0xb8a952dc638cc50b3f0d6509b913f23010e311e216fb7636b0ef59c071715a7a143473631477502751aa74f8d234136012f010b7516a1324527b10ed151311291705b18e70591),
    (128,4096,0x17d50cf137d5cf51a2f16c652605a207323774614cb13cf1ae311b85b3d12155147719d52af17d9b3d45369721e150459f0b28452ea523011e918ca175073b31b5b737219e913a47),
    (128,4096,0xc14124b10e3757b7159520a12b4bc8a13e351d372ee1921704b1018107213b4766b54a4531e54cb1075b4b378d8122452be11eeb2ca128e513bb54512f01)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_30_1024 : Span 0 14617 30 2051 309 := rounds_sound (xs := [(128,4096,0x82c0a556389f9d98f8608c43dfb13f99071291150d46d54f552e1b1045059127b557254f774621b851d9a708355fc12e11303506277ee5746712e722510ae556453921),
    (128,8192,0x229886094eaae18372068b44ec25820ae27eb1311d0ac9c5c640a26d71a9ac2984ca2293c1881da42040e420181295aac06c060a2f0170088621c3a62225112b889ec5044edaa7),
    (53,8192,0x1d31495e210d51618c29045cab29814d5898cddf0e20da5)]) (by decide +kernel)
private theorem h0_30 : ∀ r ∈ [30], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 30 3 1333 from (span_join r0_30_0 r0_30_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_37_0 : Span 0 14617 37 3 1024 := rounds_sound (xs := [(128,1024,0x434816cbd268ab8608490b9ca211aac42eba9b2483a4c62d482a2660a5283c0915410b924273b0f06648908071a156231881882c891e83f10f0df442300c093709c41e50fc83b1168c23105102425e1fa079c0f10f),
    (128,2048,0x80027f10a391a4a64e0ee8cae49f575b5463513ca2d6128262640f601e0a3e445e87f90b4488278d49ca2b1d1242948d09c132c1ce26a451638e2101e22a1094ba289079a48d8a99cf12c234901d8a2b3),
    (128,2048,0xb8eb9129c684642c290bc4829159365a91986ef91f2d6b2f281ff3ef451c320d404922e07d22decc2d00e21684e39c4bd237b37a4e8ae0abd21875022a74ca58c22a0934bbc5428ad30),
    (128,2048,0x4d5392a02968d456ab98c2e813fe9b6270979d1b18292d45560e2a0b5e80311f6a23a1ec8869e5a03826a292ef9c63d3cddd4087ac697d49a127f1dd4d3cbae798a4ba05fb11f),
    (128,4096,0xa3b3ff252285331a664a4320043d9e18c780dd4d8505e3c9fc033a9d506f281b12f01ca0f742eb05f8459110ddd5e855581fe23a93c09c8f7a86349f9b60bbc2370e90ff12820251cf17131394),
    (128,4096,0x3ce617952fd31c999cc55552c049fbc7a9f3597a3e4ad495d31864550f21f53010686d5ba02a326006fd7086941c3548d590afe731c3b1c81cc455c06854d50a28cfc74449a6a1290f1262),
    (128,4096,0x1a05537429f4e3da81936210691a29f8381e77d5035cecc46eaa905b3d18565d1282b0cf944b91e2625ce50524bd0c00b71d4342496b934a1836b52b8499df470116b04cb498a4a4198ad7),
    (128,4096,0x39d4a712d32e9ee47a71231286372ac1255466657ca1d8ca3b141bc12b55de0210b27e45d4a7a249801639d5859c6fab043dda6b1eeaef4ff9d8a75a3a1754d110f)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_37_1024 : Span 0 14617 37 2051 177 := rounds_sound (xs := [(128,8192,0x1e8a5fd38a2c4921f21d44443875250c7457fa6a529d28cf234c4d130ad1734cd38a6bc10e121e1d47a2090b4da80442e609c8dc09662507280ea219c63c0fc361afa1f085d238a64d),
    (49,4096,0x3d21f8d2967a5e847ab867e5c83044793e63c4d6629d2867308fc412aac90fce0d)]) (by decide +kernel)
private theorem h0_37 : ∀ r ∈ [37], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 37 3 1201 from (span_join r0_37_0 r0_37_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_42_0 : Span 0 14617 42 3 1024 := rounds_sound (xs := [(128,512,0x61927e18b08723e92c481240b47621f4a6245c435918113880922a121c88251a2a2113906d039845211489b0d225710a8842827a35a06c89441a446112e06a81422290f0812409222902104642a2),
    (128,1024,0x70d118115c5ba1300462c25e91fc61310fa1c043b91c34be145a4ab109a45820ac9bf400456811b48b114d842696f344ad52a59174439887d2af522d23be1fe265d078802d03544151d02),
    (128,2048,0x1da47f8b61a44420908d0a978a0db2b8048b919320542a96521518d929426e502c50a7905c423843bca78d425bc4e1085512bb23d089d4817a3d8210853f9130910e22384c9902b21592),
    (128,2048,0x50c2c0c5502063226c265242b8ba9958a4bfa43d10c257235e8b40b8823d543fc5f591c213b185684a591c0a4bc8797537d0cd14e0427083d4ba0950646df4e3115f23b12),
    (128,4096,0xef8b21201ea0ad42d34069277026b721a985732345248ba4af20ed22df80ae8045228a27b8463b825727dd43624183407d2048296e25fa2009203c21f54626219b47d742522),
    (128,4096,0x30bc8d1534b2101c8788e10e8128350a2103b900b90f7a721fe20c8286a803c20a5227529cf453a40ed236323a5461d2afe2a65457887f58252225ea22b236320a5283d214d407d2),
    (128,4096,0x3ca20f7c12f5920cc81a125ca404528c0237a82df209ba6d1a194a318445f8ea8246841fe22d9825728d921ec2a7f202f403346032165237b42ca23004c322254479889cc46a420d12),
    (128,8192,0x478481544be524bc1335487c94d5e236f2102c8ee040a7841420e108834429640f7c0e709818500125c81057d0df043f220d690dbc8e8c404a2045232608fee43452)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_42_1024 : Span 0 14617 42 2051 103 := rounds_sound (xs := [(103,8192,0x2ec502c4409c473490b4a0b56861287d216f1fb41e160af04701a4da10b7c83dc4a1f402410f10b50578a56250ad8067a0e548f7d01a621e2612)]) (by decide +kernel)
private theorem h0_42 : ∀ r ∈ [42], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 42 3 1127 from (span_join r0_42_0 r0_42_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_45 : ∀ m ∈ [45], Handles 0 14617 m :=
  rows_sound (rows := [(45,3,[(26,128,0x1901c464c5305090264090a03)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_46_0 : Span 0 14617 46 3 1024 := rounds_sound (xs := [(128,1024,0x639114a9131e4743028d061fe4a180c6c529886718ff60443f35514889250d283401ca59310c1c30f44193458cd033dd41cd220cbe920cc2c3310c6d1220c3e3041c6d1035c4350c445b3065c2e307640c30ccc0a3),
    (128,1024,0xfe1cda6d73bf8e6349522fb9e14e25983833b98606c50de8659c82c61099623fc9636d37619070e759520db414b4c3d1014c6e98f4d21160464723e0838c2b139b923fd4833f44343434d0c1),
    (128,2048,0x4192c34cc20ff1646b24f454b58326024b75a18b79964a2db55688d01312c612ce791978d6e6e8204b92c6f124d2338c8399033116e37ccf0988e5a1328445c89825565024a0c0818435),
    (128,4096,0x9adc2447f8dd981198deca6aa95d4c20b8cf9b743a85abb7981e485928578953987b182c488d95f54e314830b573df326f319014c23298328c510d944871fb303f313030df32b0753e5),
    (128,4096,0x101c3fe4594ea0ead04d60d4090f8443a499b089ae7084419528ff36d58ec113b3385919992a2925030be95d4547e12c09286348433803661106d398e50f7532b30fa312170d6108b7),
    (128,4096,0x4691fe2a9293e63c267f529396a7621404fe189c9f4dd3a5cce49e854e0dde1419073044504cdd8d145d434d86ccde2423cdf787fb93cc8508ad3aba1c4398c39aa26ac115f37f39133),
    (128,8192,0x35c700a37d368ede4340647810fe28ac8c36d2ed47532487e0d27665ce90e7a8f35c41c638811ac19a38c90226ad92720ff22293f26c18ba240b4631e35121867dcfc920a131b089b3e420663239),
    (128,8192,0x1295c41c669f924218614e4f66d2599020ff21c99f4cc464638e27e793104eba1c4ca7061ed35a38ff66848478df3525bc735f2962559ac64453145c8179c20c3fd70026193)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r0_46_1024 : Span 0 14617 46 2051 53 := rounds_sound (xs := [(53,8192,0x106051c861e131ae95f03e09331d05661577342887cf44fc667198b888c82510e6b6b3)]) (by decide +kernel)
private theorem h0_46 : ∀ r ∈ [46], Handles 0 14617 r := handle_one
  (from_bound (show Span 0 14617 46 3 1077 from (span_join r0_46_0 r0_46_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_49 : ∀ m ∈ [49], Handles 0 14617 m :=
  rows_sound (rows := [(49,7,[(59,256,0x9d113498d720d179962752611042a34070c954a2013770c40c217d217364094240081)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_57 : ∀ m ∈ [57], Handles 0 14617 m :=
  rows_sound (rows := [(57,0,[(128,1024,0x2ae236b17024d08430218dc40424d1f281413ac4fcc83353a15e001d48620a0c1c029c0bf61dd80d014009a2284c5320e0c43017001d33040792284c94e2bc01f21100620010c1d306a064511003b305c82f00654042),
    (128,2048,0x3743194a4d825042c30142727d58e131d2560aa48901b01904426284cc80ff79a47909785b334c03a00aa9b0ec6c2c07ec0b80af332e46b00ff9acc3308008e16f15f5e56028c4a029223ad634cd3f026f0),
    (128,2048,0x1808a00367c82326af187400075694a20cc63b34f27cc033af5b03e93476c74203d01330c8c6ef8ad5c0383838a028f1c2cea214e049cd7e1886286004e403b00ef21de4a40da1b1930),
    (128,4096,0x72492d797e58ee090e5a8c4c129825cd70a1e6607c40b38234493d14fa4c4e4248cc5e790fc0b5d434cd54d516cd0ffa2fcbf8021b1e8ff1ac013ac341074835f6b66d03c123cd50080),
    (128,4096,0x7fcde74a680c2fcd5d30d29558808b40068a5848ac6c4cc17248a00074200b22720af9df10898178029995b619299c34289d60e492f39c08ab3b11b2018102d114dc13d78ff9bf0),
    (128,4096,0x4c301c30590111c0ff6d163e93673bb6282c9063e28960187207c367f0e2330a3088032bd2abd32922341006e06eb27c4562b3307398f02f020c230bf82de81493d21620852cc3),
    (128,8192,0x1340178005d504c898081469e07f923b3a84b59b4d8ecc22a693da8c028d091234c00cd48764413d043d18e38c1886bc9574302b1cbf90340c80a443202d99c8adce2403b33f582d1081f40ed50),
    (71,8192,0x896061a421a4149c0eef205099c898dad625739aa99940e2858e80516483e318112a28f0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_65 : ∀ m ∈ [65], Handles 0 14617 m :=
  rows_sound (rows := [(65,0,[(128,1024,0x15009750360074841103cc0b08d004223ac5c145e8c7524a8880d54842836e04a5010c5113134cba017056802f805f033140d11b84c8008d84221348820029059005404d324cc0d20d4c3c0064c50005402510c84155),
    (128,2048,0x1c60bc00460c17cc0c8ce4390b138801210a3151060d4cf7c94a008c8444d26bc09110a41d88d709bb257823f8811a9db1096a68dda30af8447a67095a6886001fe03dcc280a99153265b113d82651),
    (128,2048,0x7c00208a9a24da48f0c0287301ce463a480a08a5022442a9ad509b27138b5541a6c25d10fa11200ad04c737a80c805ed9341193e24611fb119d29e2787c6cf802700160ba1431147a0),
    (128,4096,0x6c10143317a214a0ad214c40a4604c3a02a21956448724575f10696030b28ce073e0480654112310209278a1531567a1217168b311e4933016130af14b624d3321714ed033e180c1),
    (128,4096,0x9d8383f0c8f31ca73e9424f2537024b15c925dc51d158e311e8180c199a1552205b2a58317f1249098701dd32da06fb183134d302ef25aa101b600f3148254d608c40ba02471),
    (128,4096,0x11e99aa32a21b7c9d5d98d6959641a714f9027492ffc303b46bd339d310600e99184b323102432ce800c84938132b004e33e5db0559711019145810a40dc3358f2c6532d00cb65),
    (128,8192,0x17e82a7080aa297a47b61aac45cf207e8964c99ce519ac821c6209bac38de5a0fe9363a808d00808662821040884700904449716802b0c482651a305b420da4cd20a870043d1a20107fdaf491),
    (10,8192,0x214432600)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_70 : ∀ m ∈ [70], Handles 0 14617 m :=
  rows_sound (rows := [(70,0,[(128,1024,0x23837d4d8d36044bb31d87f8d66aa2cc429ec9bc6380afc62e1b1b621cb1a20b18c2212c9162a8989060b9a486a1486f21548f826298a266f18a262198a66fc33320cc75328042530894241fe0a8ff11a440106543110964149),
    (128,2048,0x658ff49729344c088b193a662c64b04af537f2746cd37492154d46b16c26284333382f1047aca8831f4271244e186b341067c5aa86453803fdd7997836326d14c4a1989302c21e48fa0b309060ccca899a23),
    (128,2048,0xbd4da99abb1ff7504331f6d3a9a31d8e9949243537250cd2e4e3dd16aa3365521820302c676c460aedd9218af20d734b8b23e7497638960b5a137824734d0e94be26ecc9d0ff9506c7c7fa2b9),
    (128,4096,0xde44b84e074d27254ccc1807f92e4899885f5be448f0980caa4a99220ff7b4392b91c0579995f513279421905f991cb2233610330e310c50379733303114023250b89a969715f517ed9),
    (128,4096,0x1521db79ec6ca3b1f04084a19188ff73333b19b14da5b323e13ee331830253427d701325f320592c839a43a43307c10f590bb314330b858e030ac320b3751328c1acf33ee30401),
    (128,8192,0x3b8ff1989c1a4d1c124ea37ef8e100e29a70d4e86c2d95789b664d1ca620035080ff117a8940d9fa24e933950ff1bf8ff02a0ff2d50858ed9732721153c4a0d8c4006601917a8aa48c2f068af30bf11f),
    (105,8192,0x2f78ff8534a560c0886075357899318e192221194d00879cc086621d33f17d3561ac9d8c416672a57cd4a074cd6a65771814c84b8dfb8238134d4aa2a4e3c0668f9)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_77 : ∀ m ∈ [77], Handles 0 14617 m :=
  rows_sound (rows := [(77,0,[(128,1024,0x109180007410e89ee1a0ddbb47d04e10448430030da4813c00e9019d03214080ac46109b305f000a158d07411e180f009408b102911d608848a02c489262fd853020106101e207d11d402020e404710c8022103c0092),
    (128,2048,0x29b4568211407292d28a09120e80a1833a15a19e028640c38ad51008290eca9397b10da2d18114042a24648c1005a883b12a8222809782a41758037809410a91124e864167214611da001040ba1052),
    (128,4096,0x44811c52783010d15951866024b057696376043403e00670614761104a0101b03cf0751416e65c604a011d21044006a119475d71425140f13e314a800362343424d165605b1012501c5040302571),
    (128,4096,0x9f60a8a451b071b125f070a2b4660741490799d21cb253041fe00182a40105e123b168406bc20fb710d1872056915a7014511dd001a62f30039026214b18098040f1940443106840),
    (128,4096,0x13b8c0bb97982438e4e02780964249a1061b00682420cd78951da4f062301c1214c0a3088221065017a818e81f18e0b8900826e814789db00eb95f839006b4185125f27659c2a6),
    (128,8192,0x17c00f92025026dc811251b8821046797a181c89e023b9067f80f8c2218443b9739930b401bc101816a44897c814005f84267888ec53044be110c28849004684cf7812688b6913c8445e0),
    (64,8192,0x884403a2cf470978335406540314412b8a57d808e2b6b443b1300c21988d7f1220121ac50720c6d2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_85 : ∀ m ∈ [85], Handles 0 14617 m :=
  rows_sound (rows := [(85,0,[(128,1024,0xa67bba96840a1282c39e94a66a51869061c0f13d80fe73b4464a87845641a55aa93e5163143a92243b847834750b4a08c43c01389274378c87109dc1173490ae92284a5910a821714c439814545a005482d002842d4),
    (128,2048,0x6a425c9327892016f4832106b8d7843fc21f1d2d9be014564fc2024bf30f030529188072002229cd91d01fe51bda8d11e9197d781a311e85140cd13145bc8ab95f432aaaa043c4875b19ec7710bed01d7),
    (128,2048,0xc0c9fa764d86a7e09f91344934eb87a713f739893046629811b6755618ffa070143220844889bbe18f285af1a432af808547bc019a3c0020ce660518a0c2ad9e43e4f8874a20a483448ea8963),
    (128,4096,0x188859eb52a04d5cc2f4b7b829b528ff55b079e510540be40ff15fa931e31ed72eb36184a6b1450762f10634a17135827f3602b068366302d65a057c6b4b7ae9205d89d12a14a27622f594d591a),
    (128,4096,0x396e475c370287443d4769556e1da4e67142514146901030c059e8722b0a45e8c7654c3e52bec141281a4af9231077393563240b0191d33dceb1c9a21cd3908bb1260e219f23ce1ff),
    (128,8192,0x256826ab61d1181e243982072755814f05890b4008a70fd8a2e091f5a00c4b8e7ba5c879251d30a304712bb38564003c875f13ae88ae1dbf08405029e8ff7fc8215e9fc3667c130618cc24e2f6824a),
    (24,8192,0x5e0e1b0e85653068352c38caa1f9941f80)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_86 : ∀ m ∈ [86], Handles 0 14617 m :=
  rows_sound (rows := [(86,0,[(128,1024,0x131336cdc1479c2b12e46133479d7213f0d9317b5c0d72e4c8331d545611405ac3210d27101047e50ec5113390c7d910d4a9106cc85118c41011f042430dc424331c40530b442610dc4183010437511840510794063),
    (128,2048,0x109bda17044eba0c88983031fa23dec39095a10c8334540788461324e414dd1096f513ea3514aed8ac175822c040d18131106647cd139952103a2221d0c391d36ac216c4811a11161ca3a84299a565),
    (128,4096,0x1af386a126810d8709e30dc107c165c38b35280136330db75b7319f11721302380213611461522f107e335f303e5030130034ea50c812c8501a11a810da3155329b732a95d3309c342a709410243),
    (128,4096,0xd21525779f58225585327e33693985541490ed143133d71afa5089b426552e35f95206338271af359b12ce524917a2189433ad71ad319e30c61359592e165a338c3010189e72e65),
    (128,4096,0xbbdc465fe511ac344031bd19e73289158f137a97e15030348b91fb702e71a033ae912c3aa512db1689333338be3d32533230e672341234110e10915057371213217894349c5),
    (128,8192,0x472c48f028f711ec0a3cd47b3a8b855713977ddd9d638738f129d204b20238a71da1bc3845b0622e12ff0925c4f1423327038a9a7147682d2a1352997b140f6209ab32a0997cded366fd1),
    (19,8192,0x672a19614623869cca8a31883)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_93 : ∀ m ∈ [93], Handles 0 14617 m :=
  rows_sound (rows := [(93,0,[(128,1024,0x1485d0410f622c81c23eb99ca211c13580f095f6b814555d647431f4e0c83119193292142571ccc732d94a081248ac20d00c732ee402044988b203403d2095453914003131e803501c0853013541d311141c003540a30708230),
    (128,2048,0x23f3254561ecc09c5e566fcdd2100117637e0c95c7905b2ff4a489a296150fa5fc6f808e5610492f08080e924de0e5e212287653e8b01cc33816693f30cb0029131720c58f1c0c463689242618a57560b65),
    (128,2048,0xb4a474af07386d3588a9001963a7e4bda6b883b2b1ac68c81c01d17204c066ad751c7952147487b0fc8413d1edc4cd3010c86bbcaf89a12d984504c19d8a4680fb3c3264dcc201a1e5),
    (128,4096,0x5a2792414f860da4d1c0388a17ec512d6dc5fd4089d63aef22bcc0f348f98eab3b13f692cb02ffcc2999fd9146e0309df54e083e53ca00406356316c371557f4b91435e3516932240184c),
    (128,4096,0x2c093b607298024f578c7f74f3f1a9514d34f8514f3d150fa550b83eeb866331c372b577355a7968c8167313d0a1951a2222103dc05e35a3c8697e28681ca03f8608952ef6b6e2),
    (117,8192,0x341565814f78503f5145b0413731caa97b092560c5802ffc08149a6fc6f220ce8170aceb647c718a5fe21799b8900c53249450f3ac1688254a2e0312c92f89097f10590fd406ce433ab)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_113 : ∀ m ∈ [113], Handles 0 14617 m :=
  rows_sound (rows := [(113,0,[(128,1024,0xbbc57819302a0095559a63c88368950425ab30463604c47c2819594108498f39189d4041c05421fc8913450cef12e4d2905954d26560d01a02cc5f141004521b4cc3324c0386078069025486b008c40620b0c0e102001a1),
    (128,2048,0xda32eb22f669c0b7022e4331d4a4c5540c55d620e4bc279190a33b6cb304739a0725ec09fcdb1824519f0a41c1f8011b545eca9516b8348025e09fcdb3029c01c421004e3333f214a0938c5798d20),
    (128,4096,0xf43b160b0c24c91968441625e7377d52f915ad04ae915e161c611d06e9102b063022661154440532aa4175500e1694308f03a315f122a005f2010582aa477e5472003020c4149a203330a3001d2),
    (128,4096,0x387a2a94d79bb8d89bf808a1b3b18cac9cf80fba8995d239c769b9192fcb45118b188ea109d194c0d078966099fb580808f10f5cc62cf2b3b377c13ff2b1f0be615f634b221fc272d0),
    (128,8192,0x1d191dd6698d811d592ddc1f8015b439aa8ee1c7d262b238731ba44c93a64bb314113210e05861a4374e99f98808c270600b001ab9431e68e715aa0b8c4847cce7c5053d063804df408e0),
    (47,8192,0x6ff141468144052004a9ac0410ce4a09238a88ff8bb01b74224e48493)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_118 : ∀ m ∈ [118,121,126], Handles 0 14617 m :=
  rows_sound (rows := [(118,0,[(128,1024,0x5f76d41f2221348e067a38e672718447631c4c636bbb12b969667238962623182666399f4ede998229119a727a986c60d9a56641ca1e28da9be2080ff2bd40930f6c223060cc732984253155c4f5100c0110bcc313058c143),
    (128,2048,0x50d169e36324c64c0f701cac996862c86bf9a3856b023dc5719ac6325d2268c201a66313a6a24e67cb2e332e655c4244b7734d025a8e79984395ae6d604764b1991e86418c350b6414ea654651d0ff),
    (128,4096,0x13f32e937485442342139045181339112ce51273814516011a6341b15531370359e179c94ab50b871c0965e3160153e74f632fe915d30f0389231ce36ec344c30dd96cd9067949e325cd2eb34963),
    (128,4096,0xa349659362e74603b231e2b9d3f163633a0539a78da9010128938201ff77e3233b2263fdba4d87dd2ac7f8c098908ff74853b792b01cc41af31987319f314e3905358f56a9317738ac340c9),
    (128,4096,0x1d2dd59df998c38ebf1e2a8a2118111bedce4a19a118b51f736a9309179df30af9188919221be30ffd52399d10c73142382c34f31081397f129e5075921412da73017025377f3),
    (32,8192,0x264bbee87f8a24c32047e57332b6356069de8d99b2b303)]),
    (121,11,[(59,512,0x17d41ae860ea12e3122a124ff9a911424253108aa096412008884044480f019891285a42810f2024c4f41e7)]),
    (126,3,[(15,128,0x114770ab31e266470a31)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_133 : ∀ m ∈ [133], Handles 0 14617 m :=
  rows_sound (rows := [(133,0,[(128,1024,0x14594d0d98e8326aae61892030e008034420d42ef23300bb8d3a49192f229e31d5294367535572161801812edd0e44c8935638887867a9239e688a086004b0ff12104011e74eb1120878007c4457030827c15445740f740c70604271),
    (128,2048,0x2595f38894107188905b7f202404ae39371a6e8041ec592f3b0885ac27bcddd305ae79e7f20d810bc5bdad246b1420a12002ea2d5404267d47081e4a6fb1ac668b8c0453021b446668f306ec246900a08444),
    (128,4096,0x56f23633d8c8a0ba0a2a07c9252885ca3cb24d58b0c301d96fa2f234e133902311531188e53de1fe294aa86810f653a5bd039e0cf5c41ddd1069d11e51494b797ea1c0a8f9009e094112d7690396f5c212784),
    (128,4096,0x21b5545459a45f89181cb7d65a060210cbbe1319e90f5f345c91a715450ba887c7446ab01991378c2be260140e1eafa40b3162441121aad426b1cf216ed72671c8fdc6b73a5e96416fc2),
    (121,8192,0x13411445a3ff8588486dbd0a9d8e0413705bc1e8e53e72da19f6b0e853c42e24bc0a6e64d478790f2358ba8182c426ed41ecff45610b9e0536243d7e82aa046db08e48b798e88780b1d93282167)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_138 : ∀ m ∈ [138], Handles 0 14617 m :=
  rows_sound (rows := [(138,0,[(128,1024,0xd423aa0772c850e386f09652609158238d084292c9fd2a10acd42f122820a5231410486324d4811254c82da64501e21bd0d1817c832224d13a22c78c5845c8a421c88452258811201485420b481e211480c203c815e06902a4),
    (128,2048,0x1fd94fe418459748d5217d428c81a0a2f928d433c43a78fa14532396471c8a62348262247d0871a582226a45309b7228e25f29699181a2e244cd09249a6909627c042aa158942923c681520ef92962),
    (128,4096,0x371394d17d127a903b92d310fb218b964153236f269c481f864e242b84a9423922fc22134638209ce306277f29dd82fc258541bc26bf41df21b5295442be215e25962848250c2032231740f025ac4),
    (128,4096,0x8b947e12d920ff431dd1901158913ca55214f3924791c6c087127c14e1c25f14fa926d16ca90c4a3c746cc42b0247e1018252e14cc90fd59400f204749158c6541a0a0fc27328a104),
    (109,4096,0x494207725c72498430340b322b123e146638086263f22f94e6d49478a3a411024be245c45dc28cd44912182afbd25362d1323922a64251e20e34b9c21e24)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_141 : ∀ m ∈ [141], Handles 0 14617 m :=
  rows_sound (rows := [(141,0,[(128,1024,0xa46188f16273543d64a0130326882b33f7826356185f54e60d10040cf4538802e00d0874089203e615800522a880e05540e05070113216147fb0d54e05214864302c0ee337404a5088c529088c20913400b50640222010c0d0),
    (128,2048,0x581a926e6764cc17739561fc0a88807076d515fcfb02f0914e5428cb48ce01c7664faa040ca11c57e2856acc1f128795ae44044df602bd51900730e70aa4422570364c2000c2935003a58c083082),
    (128,4096,0x99e22c0521b31cce0ec20dd049134b423b55449040430d6079d018b80c251f007a531c03127635e89b2213c50f400b058e90209509827e421df617f8262257703a153bc300430403007312803112),
    (128,4096,0x77c1cc31bbe07b3956481fd12439274303584afa84d958f0416e581a9d0301aa8aaa920d96029d25ccf114d9ef3a98c9a69960e863e908214f437c29f26b53116b11854c0b25707310),
    (102,4096,0x362981773912add04b3b197976903f980269c329fd32aa590c093d700ce5a5d82c394d02b7919349bd8a8338248b45f84fec33a13da11f02260345)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_142 : ∀ m ∈ [142], Handles 0 14617 m :=
  rows_sound (rows := [(142,0,[(128,1024,0x5189346112d60317bc633762df06518bf2f01993474f2b2476918a32d58a5f2fe9a6670e89806709ad24fdb234005103258c0c94494afd1cdc0431464133344ca030924949212424922f45b113dc393024c259029c0a70c4c133),
    (128,2048,0x64d2b48af9303a4c2ab4ee61a81902e3fc368ff41ca7b0f5f290f912c60c4cb39c3610a479185a63ac837a02c40da54bd4309eea555d60ff21069404aa69e4d6686fc3811f1046dd4e114944317a6d49db598bd3),
    (128,4096,0x6399074de598530b3f8bbabddc8dc48ff9c137e0f9a40af0d06fecc0e248e270e530c2bf48607fc51cc168ff7fb9433372a57c023ea8264163fd8747f9a019a48ff7cfd5003523362251f096d6381f3274941573403),
    (128,4096,0xe8a2501a6003fc6e9d6a8c998edb0d99ceb12405c7faa8cf0bcb5d1a509f0d297c3d4f9b382b348ff3013be9361617372be2ae57cf366b0f4fb8af8bf3854ba419b1d2ac4985019ec1a3791f0283),
    (100,8192,0xd2a77f10ff6418ff0e193f0ae91f2671c7235ee0e5503156bb118cfa730b11fea4f3216a920ce34321642be80e355115f6c99ad29d724e13330a408308d2b66d1e1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_154 : ∀ m ∈ [154], Handles 0 14617 m :=
  rows_sound (rows := [(154,0,[(128,2048,0x7188aab10f68124217010b05b81cac659860a163641040f608620a3c258cb2d84d3053c184c1e48143112605c449d00eb058422481308773013805682b985bb06d4212c034812d02161ca81e18113058200881d881130072056808980690156),
    (128,4096,0x208f1028c7a5e900a30823088b20020ae90c3c273d072a33e30c0b0dba126a0c7b123914bb10e90a7200e417790e7a11830a0315b22cab10730ab910d1088b01440eab0fe10c512f0f421cc605460786004429e40e66),
    (128,4096,0x1a4a0a43c705af5082e092b3033496f98609af3a874905c98629127e02fa064c858d8731864100a1a9bf013183258bb094b113e499fe96ac97ae8a0e06384309a344dc149b117b057b19723c39ef0254),
    (128,4096,0xb043c1f1844981e53bb18555b8ddbd558725163190b9939987008c649797dc40d21ee3310b38490fca4f012f2ef228f4474654161e46243640b608b623b21496529425160ee22ec281a4),
    (76,4096,0xd3588bd94b1391706d89782ad02034b0c6d318fb3b4a9b63246302617467a2618a49eb6045642726e96b23c)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_157 : ∀ m ∈ [157], Handles 0 14617 m :=
  rows_sound (rows := [(157,0,[(128,1024,0x7984d5780681e9630682784487a88458a2b345a1cb74278992679207e8c1c98a8d380ae40f0414e3f13fc8b5aa762d8bb3a8780a7ce2d092ca303a642118a1ba1800903fcdc42d0c33106d01510cdc0910cec051108c45d05d02d4),
    (128,2048,0x41d40f023c035107d757a45bc2119ea14c4953d95970894b163014410acc1401801506d7d0f63024e7444293c5303ea4060551b3c545b886cc43d8ff8c689b584189de456507988785d21f88532834a09f1),
    (128,4096,0xdce47e96447b1030842126ebccab1d6769b6865bd0ab511d487b181bb9383508fd80ff2256849b2ba804e78a6be904210ccc519cf7f7126bd2eea52217bcb6ffd64f40a415b876c33705470b481c30131),
    (128,4096,0x4bf208ab876838d8a553aced1b589b9481e26ab8a0bd5a924b7a3cda86012a3543bd0ea13f012a18947f217140cc353b10c0c6274464919393b8536a9d3f97c00cb9a5bf1033f824c4),
    (70,8192,0x18c208e84b0c26f6a7c520bad041a80b1a7c9a8255cffa8411176fa0cd0633a6207b22f889a69abd4cead)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_158 : ∀ m ∈ [158], Handles 0 14617 m :=
  rows_sound (rows := [(158,0,[(128,1024,0x1418d0e39acf3f2ff3af43ffd716e1452b321f0e3d185763984c585135c0c32e4e3814a16651150cc7d1df4b435b15701491cd1341c40c3104cb970084101061cc031c04de9298485104d48850cec52109142c310c4081045c245),
    (128,2048,0x97ce51562f91f68e7c094c53ddc329ea6e550f185934de2b79cf89978193ea7215e38e6a1a6861fc4658e10b4566040651899e569ca4dc5181a33b5d247c1988a617f86719626886fb492b0575b48a3f5),
    (128,4096,0xd08e87b52b4c4684c24c9044d62db5940d09fab88d25b81c0dd7c920bb86293a2b4819728cc60ff59e15547241147751d3320e10dd116d31db7585181033af15295880104f70fd10e05421125917343),
    (128,8192,0x4175c4e623a7303739af8572ca31c15410ff7c50b995c9786b6031513a1b5c37e275411109b9285b42601b32051956c5bde668d1318e8fbcc1e22aba107318cdc5b1e2289760de91d0d9d2a8081),
    (68,4096,0x7818a3cdb69f082fa988470a768a43591e19651d1799990ff63331ca1eb0776738441bc755111)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_185 : ∀ m ∈ [185], Handles 0 14617 m :=
  rows_sound (rows := [(185,0,[(128,1024,0x1562d2022333eaa43041c4d52d314a04390acb12989ce21b905a016ca110190027234c01911f44385245436232047b24f45ca11b8ccd31bc0e75160526517083124200711214482123d8bd017c44b3024815001c83a10d80251),
    (128,4096,0x1a40789090603a9149b04ec51e3220b333f2678529a96a0020d01e82532129403de31ea173f41f522676195307113c033b61082167741a405b4005c152365055236200b02ea01b1125400050037129612c600b90),
    (128,4096,0x1f2203d00283145356e130b508b23de508211500108020c40a4701e0a193195638120d071f9020f235a2068527115eb818c086134dd82ee51d937e1107e245a00bd073e0632400400e63839156c1),
    (128,4096,0x7ac0d751d1b1b7421a910f7344c59133265121100a5061206df2a7d038e63141296107d1ede529122b743e12a71343e03990e53145571152d271bc01703191831770117224a4a500),
    (24,4096,0x994746c6e2e090600ee12c81fbd06810)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_190 : ∀ m ∈ [190], Handles 0 14617 m :=
  rows_sound (rows := [(190,0,[(128,2048,0x57dbdfd2583fdc595f0ce66fcc2f8ff85657d138ff0867fc952a9bb498672648b8ff5c047d5cc95130ae68bc4fb5a46937a292e500480f1fe314af89831e2e198c4888192be296438985b1fe0d0c8c0ff14f201dc5598c4302c204c7f81b300e60ac7f810706ea0b8c1d38221),
    (128,2048,0x3d319c3fcec3b0d7b1a3fdf99c363854ea3066f19c99c786b50afa0857283fccc88263b1279e4dfd2e7f3e9334bcaf9c42bee1cdb918af1fe2987f97332a9285e4daca2323ec4dc12cc99915f6d845dc089831e87fd4a91f),
    (128,4096,0x4e86fed7ce0c0c9f4d8065e387f8741c0ecaae18e74b202bbc1e4d6b0d18408ffae43c7612477493375f9988194fd4bb1ff0eee41275b462b46fe69ad4755e9640975919d5708f9733899eac08ff059900d51693),
    (128,8192,0x3173ba00d6d53303d6489b92b47463fc00eeb7a313c4a4e8c843255c366815f3f091f054a969c5fee2ac07015a9d207f9264c91b2eecb72b08bc0af85007f8414d0b924cc360a1af14dc95a03d43e080342997f),
    (17,8192,0x12a47fadbe5d787102101599f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_193 : ∀ m ∈ [193], Handles 0 14617 m :=
  rows_sound (rows := [(193,0,[(128,2048,0x17a6883044a359af5a22f1d0ff527fd6a42b045bf09da840e4564c2590f2ac4111d55ba0721e66c44ea0fca1f44fc4c81da32346fc73b9f531db24204e4d189e06c23e487e2088704820e047ba06f319081c986491f0fc21c680c085a008ee03d40bb8362),
    (128,4096,0xe460652217ae2edabb84fd5c09fc3790f0c6039c225e21e0d7424e80b88600eedc886427f2000a25e089cda0d42bcba7082d1a8c4088c8e5a6413ee4a427b101ec486d451e67c5d110edcf884be88fa50b020a0c221c997f2624),
    (128,4096,0x313a19f903ac9fecb200a8c6b29ed80e5897625d014380ba6b8f49c5015793950493b0a7d82f88ac8855f90a28a9293f83d171d34fe78652df61a47cb7d59e18805531041a5a87621a84c118fc7a53349cf132c),
    (128,8192,0x2a18489856a45bd02744ca13931b0e58e7091d3449d38261d31450e6d40a8a2e9dd4c65223ff10b428210f86ebbc6d51ee0054306aa24bc591e4fccbe2480a055527e6473e86d5366d88c9dc0ac23ba1),
    (13,4096,0xdd93f7c119eddee11a764)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_197 : ∀ m ∈ [197,214], Handles 0 14617 m :=
  rows_sound (rows := [(197,0,[(128,1024,0xa5899865e39deccf00ec5e062e4d9d25283695d04021012d4d5269d4a03794541223c21667044f032594ff3114c43217844a765855706b80632054cb33360cc720ec451633086b01b8414415842730bc82100c442330504342),
    (128,2048,0x12129cb3a4e2e78462a23f023823651a48df2000c66d79269bab3a56176c6b28b1b05460054a6f0bf901965a68462806e069e14cc66b480630bc3414418e10444ee244647a100543be4f0c213f1060),
    (128,4096,0x4e631bd08a2127b09b5b4d76cbb13e33b463c6d1999203814c9106510ee437826dd22ff567a0a55150f008d84a265b8392d23b4029f36fd315c00a926d13a0d2af205ba2176217b1933503113390),
    (128,8192,0x9068835480f6ac9534a4130fc1ddc04680155ac3a118c502e913a9c8a14c0ac695e727fc0b299c0ae6a413e580239443e0e3f532102b1b8c088809239d09ae800ac28912535e0f8c481822a05),
    (8,4096,0x39914f6a14fef3)]),
    (214,0,[(128,2048,0x18b0c2730343fc7413f23665c860f29c6325a47c2515f332e44e47168e73452e304c2a983a37e93450e8ff10a47c184a8c5254234dc0299d2717162bc7f93c50e0a220cc5c91b32ef2401c221bf20a62747f8d12be220c23183d3098e02841f4827304c6065c05082b5),
    (128,4096,0x108c6a632d1a3fe3a48f863bb9b292999a615f31c30e9323e927a1feccc61992e7663a86b6065c0214663e760c925fc62c328c03fdae25b3cc62cca56542a40ac8f999184d184298cf88031956c90b8a63999a2887b8fcc9e995f),
    (128,4096,0x1be8dee0c5ccd88ccae8cca2e6d46078d829d68744b4cfe8af961381becd7a8f695fb373082125d304d3af9988c738c951e3703734313b851b496dfb1065280717815cb30a910c1713b37dd33a6b42a7),
    (115,8192,0x89854bf9bf5f04a3124cb46ab4126bc8becd894601d32f88ff024bc0f8d6aca98a1fe1d5319a5b854af8190ddb23fcaf4a05a32a295f32b48950cae861f02be13c72fc39ba645ab25357)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_229 : ∀ m ∈ [229,230], Handles 0 14617 m :=
  rows_sound (rows := [(229,0,[(128,2048,0x858e418452b9b47672e4bc4c48a58704f28bc8790852ca079908b093c1090217d00e086c128ce72289b08931fe8708f96521e8040b7520b1150816345721b370062519009a063329ba1bc4538902115043c1a50330042215002c08030038207901008061),
    (128,4096,0x27c4750c74042ba656487cef20628878006f6c09da9bba239070b82d21e91a17903c884b39278079abf4904120f388e7d061a17a210b205de94889fab8d2105889bf0ff65a013e5101129112b842b5104e3049d1204),
    (128,4096,0x5e8008e2067a8f642c701680de20aeea1231b32500888e68998286ab183216588aed15a8a9621edccffbbdea02509fb01b028f324da215d90f54931f6114e4218d83a709c96e3180f157f164313dd4),
    (98,8192,0xbb98d50620a086a1024d67484837204be87d6914c1275a044e8f2e8dada0c02186c4bd4e05111e1084f80276420b11bda2c0450e620ed5)]),
    (230,0,[(128,1024,0x24d16697521640504151947213c8cc71464c9d1cd85fb376c42f33ecc623c60cf7131c704118460212ec5811061451309441c527440710584a4139cc2f33f052114ac5131044c72127446632604641170411312043250384251),
    (128,4096,0x2b7564a162d3245309d157a175d12b11435162910cd51cc139a70d4366a11511890135215013381302511cc1467353e1160146c128235f510d6124d50f910ad30f7160b91ba10fb329b10a3505a506410df70a41),
    (128,4096,0x25f1c1b177d1ae934ba12733392109d16b5108912a317391c2811ba15ab329c364736ec329b1681b47e165b114510ef1912306d5219179d119e14095133168b1946142f722737af309810b950251),
    (97,4096,0xcf33c7b282352217a0302f341b7f707ee21ab1131f119a180e107c1011327f5af0133b3c3712b1101612a317d27554159b13593)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_237 : ∀ m ∈ [237,262], Handles 0 14617 m :=
  rows_sound (rows := [(237,0,[(128,2048,0xbe483e80895844a8808a161b836ac42f80d9323306524c6499401ab034064c08d1016a017843dc08f19dc25320509474a852004006ad4e6981f210044b80a0486e61f04434c9c80640038022c85f18285040004480500132046016c82098293),
    (128,4096,0x7ae8a8b2a250541057420c1237d06ee297036b05346205085e6933a203e211230e6012b630a27ab07c3012a54e404400251539a941f62b33304000b253c0629059661432016022301e8020261f703be232980292),
    (128,4096,0x335102e1143635d901613a300178005977993dd9d714155009c825e8218c8320376604dda9613dd0032731016508083caf682812b4db3d5924b13178049116d9907914d8224184794f62201840a426),
    (90,8192,0x281ba0c1522d35e268993a94978d7c14d2c52a011993d340b5aa8c3016012378c4de40e6013d9838090ae03ee32c22bbbc1f5a0f288)]),
    (262,0,[(128,1024,0x258fac1ff4b1a8d3aaa86ee928ff5d8f67ba88cf43844eaf35c4f9d5588d4e7c434c3343e6e3754ce41178e5123155c5a30674d675205b4150e53c1658517302952490344f03460cef32bcc7c7208c2870f4418304cc10509a43a9),
    (128,4096,0x1cd91f831f3331f716c33dc135b361235f810c11feb0725a63fe3d448047f9254a2c1b67c87758b799da9bf2c95e38ca0ff15435c732c5311e100c332b1fe4cb2bba275a3fc564d66cc4ecd7bcccf8cad87f8a1094399ce8ff0071),
    (128,4096,0x69033cd9d379241395b7ae51fe2606e6625ea629622bc70a1213470a62176315a57e7de4eb1ddce440a536e5720e0407f92b5b4e496ec8c81c915dcd18bd91f22c558fba0c3940b99a59fd1c16db62314b9),
    (67,4096,0x77e4db6184bc86b183815f20837f7d247ea1c8f8309aa69eb62acabe849d48297e9b9915f47930b25)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_265 : ∀ m ∈ [265,270,277], Handles 0 14617 m :=
  rows_sound (rows := [(265,0,[(128,2048,0x9252ce54ba123d72d025881008992693e28f4e21213b042d4fa8c3c1934713daabc5b3035a10bf461a0aa098c02ae43ca98249121c6255068d065705a638441211841096617c439880e405aa175c2b90bd403480cdc3a88701018e02840688152),
    (128,4096,0x3c12a3ccc6c40f0144d1dd05eac4ef606a9ccb04e3042348e104770b7c33684f9190c9384b6f09dd8aa321e7836420a540811186508e8ff2a0b2d4423102f7a24912d62342a076734882ca0159416672e1719e45554),
    (128,4096,0x775e33c9fa02acf0817ea00888618b0c68bd6d982622218d3eb5ab1b26c0522992f6ab687312b855b7103d79ba103678014834446010a545a014e2133fa31976b240de231b15c314296336cb7037daa),
    (64,8192,0x577a13d904eeec3f107b29ba922c8c7be71dd1436087abd687082a4ba4a3d2f8840f00bc190af10f)]),
    (270,3,[(10,128,0x9a2604398c1)]),
    (277,0,[(128,2048,0x23421bc122f059ce7ae245a2280654ab85116224fc348c5c376206ce8fd09fca5ac6a2c4d82901405da2ac404c19fa0ee43ca739d4249e4348cc38812014a807c40b38da429ae2a84ab482c1140235500b507bc08ac234c1d881e30ae40c100d08331),
    (128,4096,0x258a2b51fe745c21cb1223fd78d47bae12f89b50682ba2d4dc4a11f0c3002a1fe41a8dd2298a27ec60a26546cb1025166265ac8750c6847ae32243d62c5300b78de60724858d01db89410f41a14175420147703f091bcb32723724),
    (128,4096,0x1366f6c695d820a8673395af46334332f4e69c935afc27324bcf18a9dc8f9973eda895ad6c48ed526318ac0213b13fae323f1fa60485bc1bc87aa9be3199bcbdbe091ba5ac0a2724648ca316fa7e132d247513164),
    (54,8192,0x577ea9851be54a2544c68c17cffbb4086e8235821eda125e88d188fa46144d3e2aff1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_282 : ∀ m ∈ [282,333,334], Handles 0 14617 m :=
  rows_sound (rows := [(282,0,[(128,2048,0x1e21ea5225238552bc9d6a30f44a50c510dca2f1400a4b921cca230a1844bfd11c911f43728a508c9124542384429143a2692413474085c90ae80f040568b5111721d281e08a6404ba172435e05b20924101c14d04e2063200440ee009201d2),
    (128,4096,0x5bf123122ce927422df11aa134df00920e522a8a0c4400e923b140310f890e741a9a3de50a643f912b81016c1a3d28f11b5938411379af126a04e46fb40cee2fc8035e531260b44ee4155a45c4212238924b921172),
    (128,4096,0xd2c87817c2222746c07040ab135b95f0a49621231577c4af94d75182d23a4515a2bf231c2093158b2652954a2085900f4512a6af710820841376f4acd27315d0246240869673206ea12890f6ae21ac4),
    (50,8192,0x3c492bd4a79ad8878392a681c07da07ac149505a44df54256240c90274453c2)]),
    (333,3,[(9,128,0x3102b23f30d19a52)]),
    (334,0,[(128,2048,0x6d5657cc8f1a1a71346d0ecfb19ce1ff36cc7ba95f321261cc42cc933588426f6c3c9b7493fe6b39cd24b6112046fca198ca734e673149b188331b860d4c45881730e06534c57b8dd30d4613c7f92e1fe0acc0e3837303e61cc4081811905a607cc0088281),
    (128,4096,0x207c99a2889487ec93a6880091f698a99034abb894c95f50e179c31bdd0c433349061989e70ee31cb313027e7c56566622068c265846758291a24c4613457c374c424453a454e46e2481cd35caf827886e11f39e303492ba3),
    (128,4096,0x68134d8f3206a1b240f230e624c6fcfd11faf898ff9a572a1511f5981fed0c65c0642a73b2637660b2604c63da47d77cc40061e9cf894fa4dc90c06253fe66324044d328d09c4a61c340c5247f9761bf3ca97223),
    (15,4096,0x85b30a831f89)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_353 : ∀ m ∈ [353,358], Handles 0 14617 m :=
  rows_sound (rows := [(353,0,[(128,2048,0x2308334c5f198c3a4194b88530942011e05bf8be98c84476408855f2c0b044802a08988026405a623a8aa89cd706486600a12a9333e623ecc6ca9e5608200a4857c89e006e001c012a092107e4428405883e2144024843288170078008c00d081d1),
    (128,4096,0x11f0326811d83b9411e324600a410ae8192555918b0704731e0362f273b2056208211323011a5ed79534053233b41761043203a00e873a508fd30c00622104b057000603004111a265d36fc07282530041974c31),
    (128,8192,0x3c4819d946f9ccb000da2d9f020b091091caa4c0932d6826ae1c584533358391d484bb23fcfe6013805bf82b748166c0d732ed8ac088efc085b62b289b2491128710436630dc80dce0be414ee32924098a63351),
    (4,128,0x633)]),
    (358,0,[(128,2048,0x15a95d2f3acd940ff8af61c24d5e9991fef7c66998a391b86a555bfbb301fe2196f867130f2b085f1184c91ee21b24b61a341fe124466984633e0a649f997b50806214af90430d2640dc33183632fc22d4ef86290aba0f49f8ca30c8614a4029869309460f4424a8253),
    (128,4096,0x30c188abe83a1fc5e1fe5c66c806af4e0f232ce57d2e94971cbc8da464f5caf87f1a8baaa20889999d49c7cb9a1a2598ae0ff2c132531fe0dc62b5306a3fd7b043707faab49f3993119be13f22791d794bd1200926ed3e83214b6313),
    (128,4096,0x38824424df264100f7487fadd558afa78292c19374eca4a094838398c1882cd4e0cb1ce9595f48a31861ff25a6c2d31003fc4f26524cbee52f8d0548fa8bc95f95f92631e03c2a36183e77b397dcfd303733fab),
    (1,1,0x0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_366 : ∀ m ∈ [366,373,378], Handles 0 14617 m :=
  rows_sound (rows := [(366,0,[(128,2048,0x9bebc971e4e2b84820bb4790ce625ebe099254a2f31d534aa61b144a480506d84814d4e0c9cfa086816baa1404528ad87084e014413089b7304e18c452888112aca21c455a89623e26d441d80811aae3fd458683b103d626142397f01f603841f28175),
    (128,4096,0x2402b3e8dada8c2dc2f281e38d66950081609d08a1e8a0e8b1609e12a2393f0e61384126127e0c62d54a558a15a20e447c554bf84929c4ac8da90d8a6128bb9ff3ce50ff10c510d15087151c708a745bb135b2d954df513e1),
    (125,8192,0xad715b3886cc9f991447c6e70450b70970d4dc02a40b7cd8a49dcc7c23e110d4b80c9e064e79570a788531c084ed795094092255b82e1a475c428e414268e5ca536a3ba585ba0e92c513e38ab047782a9ab)]),
    (373,0,[(128,2048,0xba8176a2aba1374c260a069eb39847a35231c11d09e7090889b641885d234800244df089074e22cb65083806146864a403f0994111487e04bd395070f647b10739896310220c282ed05911b1642c81800f4114ce060802a01e1066615e40808124),
    (128,4096,0x95f14a34a98a206a8a636ba1fe16a22f401c2cce480a86daa211490d0897ce8644ea147b113284fcc38b78aa0c4c2251d03ac87e20ff18e4ba8811d68b4f81e788688998a0a9b95fd114493dd0c7b8480a7c214e898d8ff),
    (121,8192,0x27da061ee2fe132d0c9c904e0612b13e6d0aec9f48208d136cbbe1b56aa5031a37bb839286c4e0c935a816f2a5a108c441a00894580816f11548c7d4311a0a24501c3469b123708f314ed0201e3)]),
    (378,3,[(8,128,0x944692091c6)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_418 : ∀ m ∈ [418,422], Handles 0 14617 m :=
  rows_sound (rows := [(418,0,[(128,2048,0x1d1b250691a4299323360b600e4544990b16067e38d911971469864cc244a40a245607e63d5e115425e2ed01a11c9e55b00f517dd13763e089e8805b07a605044d8864b0666056c4fc87420a3610ac01c80b20ee60988053042a071602700d580c902b6),
    (128,4096,0x16d927ea12c78aad8811931887d31d2f6250631119311b108e31592fae961ce31e1484be2b9a8c18bed050a06d0878b4a06a3375a204b04eb19290ae930b3100b2363262b37711283311b231a2a9a005b0251ef265a2d1a5cfc),
    (100,8192,0x150331a9810ac25f80ec134cc84efc868617da236998f88d2d21eba425e690c26db3345a1fe8a6f68353418e9ac04baf66e7e23c1890282dd6078b16d998870702c)]),
    (422,0,[(128,2048,0x1dcaa8310ee64cde77895335d73825e70098035ee6ff1cc82a1d1482e6c04518b7c114047d9eaa4f16ba2d85d43991a11b8e030ce7a874509a696849c93f4776859496a85b13b8a22043a98cc30cea2d6c8388335130607042a3824900a600840f88071),
    (128,4096,0x5590ef20b9ec9895b32da55bba43c540c459cf8186e8ba78b20288d0cf9984c89859c981a16ed42ad399b70898bdcb1a861999b1861991edb55c84709c92beb8becba9e284d3c22cb0008d889bf91f38513bb775e5),
    (99,8192,0x96b121cd88e87f8d08c8042175146d9b848c3166aec503808489c730a221588bbbc6e5636aca9b42988d414abc6ec0162c28649d4ee60543068bb7d9476824533)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_429 : ∀ m ∈ [429,457,485], Handles 0 14617 m :=
  rows_sound (rows := [(429,0,[(128,2048,0x3ff229ec5c7133613644a20a700b929d606d5a771a0f633e4b501989a6984a04034c88187a63fe0098d2990da854242088201979329043b0088308c20d4024888b302b60a403e0c02001f028441a002a90448032c1a8003b0113040c03400718192),
    (128,4096,0x454c09a50a0dc1c13b98e026140ef14a0cec15481718620093497be9b0cb137e83190450f3e791f0a7333505a222e7b382b5ad61be91e861d33623000d222f357b35f0224a6490b3a3011c034c20f730fe22e301756),
    (96,4096,0x242807060c102254ece4859c1154119cc35b987ec485909497b0b9d4210a28731100c9527cf31100e01d0305314f58c2557345e0967b70709d130a66)]),
    (457,0,[(128,2048,0x4aea696532c062bd8c1ce48144437bc4a40e4cb948bd2878a83a52bc67a8809313e24c8c020c3233cc642853a8acea3eae5f5883d0ff3379091a54111a19445a0434213036c1500071049d06921e13681aa0e72180a13800f081d1030c16c41d38214),
    (128,4096,0x81710461828ce703bb862550af512bd7a3e71c21ca265264bac23e1204661a5a087146168abce43cc4aed92116c8782e221dab97c0ab15320cc50175aaadba9c10f8cf126a916e122c720a425c73b490e40342151f646ad),
    (85,8192,0x3d6e9601220202e83133cb791d8aa846621e951035594f078006f35abf45eea0bba2ebcd1d63fde13a8d015a7ab842428a236b10ea20b145a5241f81)]),
    (485,0,[(128,2048,0x5610656620855a380268845be096806524bacc1011c2392c816a43f10ae25dc03b88acab8130dc2ec547939271260052403809d023fd03d292b187d33a8c884c58e17701d220794d7093d11a461b085e80482050023040c983a20dae018813081e0),
    (128,4096,0x61fa9e282be88d3b1b782e1833e0d3c10f070196037a806cf21ac333906640158217d244107fab13d10ab52623032673a1518070742b970d622f610e106e3135c11ab38c50039602d9023a0a1032511ff044010fc3),
    (75,8192,0x4814469c4820114303431977008d500e9e9ee4dab6ae6a307083dc4ca32670161f2006e48098830d56a18853487122c48512e13f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_497 : ∀ m ∈ [497,502,541], Handles 0 14617 m :=
  rows_sound (rows := [(497,0,[(128,2048,0x6c236795268d620a6008fc0f3a37f68c820780388127101620bde500882136e4768833a27808ee0bcc13a00914694822806b0947013080ac0353a0b210422d00639073511e86da474810b006e20bc001909900c6c0e881e9086105220c842580020),
    (128,4096,0x96d44180760297a1709238f135c1d6407ca195950aa400858255974b0ca058500f66693229314094061012714dd007863500ad2469f634a2aa255b9663b05d265c928132359412e524814e2412210e603b0111a0),
    (71,8192,0x18a423ea06d7a03c46252431a10dfaaca40328e488444d90980005609f51584086380dee82e82291104f889aa04580)]),
    (502,0,[(128,2048,0xaf062b66009b2b18347c34ce4cbc43845373ccaa1a9b115e665a434997bda147349e4c8a0531d66b384ca184d33be690451f1b4375fc25a0c3998a970b265ed468982530146120cc988467110a4fcc9688af30ce2208c308825304b2014c09482c3),
    (128,4096,0x2bc1d959a461d3009eb4938a836be230a0a981198dd1e389cfd1837199618ffc8399cbf89508930981b196b896d192089f8ea918ff562551090ac1982356e31a2525334ab325d3565136d134537df355193d7915d3),
    (69,8192,0x40673ce9cead528b30bc32d688a4cc0a860403446084fcca10a33d319b8ae54c6a4612f93472a5fec7ec6b353)]),
    (541,0,[(128,2048,0xa788120b8a2be98ea0aa0b1627172878a22aa22e03fc425a9ac49fc73e64ba1065ac4fc288ff27da1387fa62753aa7e9156518960d908809f88014b6657f4920842304a21e4b789092d0e24d025b815409c22a0c87109c4114c318c0808848074201902460081),
    (128,4096,0x3d34bfd23e0ee8a7ee4202c723d5ee594d88460e927ce364657161682064af844a88799b5ab88c8e89ae81aa199251cb013e2514a9c8d42dabd09c5a93f99c2533455e44ff10bb18f1769143ed7292a10f7125137770c91),
    (57,8192,0x4940e7c0989ede0cb7215fd2245857427b671cf891b87f917d57c0ee9c72332042d0d03061ba)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_565 : ∀ m ∈ [565,574,577], Handles 0 14617 m :=
  rows_sound (rows := [(565,0,[(128,2048,0x1bc1028947a01b7936ad56d04223fb6c0e108cf754c43ed2c1005a45e348421489627e07848ed42f006ba14542aa0d713b4e96cc8709811022e98044b40f9746622040eda05a436c26b3469283c621c0350411a0272208818e418385310288094419c8240),
    (128,4096,0xa9c3536833f5c5cb962962d0ab04806e4f63d4a9a10896d4af814208679624823a22c3a73f0ccc24c8b56a9dc9f8376a2eea473b97a26703e0889d8ba21cf969a9b714fa45c1350a158be49b520180d891ff42ac20bd0),
    (50,8192,0x404c438681f80156a1719e0c5412c44832a700103ea6ab20e451b90887e200b7)]),
    (574,0,[(128,2048,0x60412b864a8d5d188e35486100d1d98161a2c3fce65ae396146518c60c8583aee2104d928822908c2a34c9b19481095204cc8958d196022388c1d192a313060ea43e583a308c2298c098841307ba0a0c0bc840302f228cc0b98149045204c41e98133),
    (128,8192,0x8691802cc47020371296181315b95235a3783a8e78cda861155639181ecc54868a530531a2407fb07cc28c63b850c809698d4122438338bc938a47d6643d1fe0e432b018de8ca4463c41261d82bc4ad02290313698d40c27f204f9),
    (48,4096,0x35499374ac6098f99bfca5c1ba54c041ace19ba19a79bf4909668385f3)]),
    (577,0,[(128,2048,0x42c73f8ba117dbf0916127da1ef21fcb0d1712a91cf82c4767dd05a9522ed75cb996f70e0b65d0e8b62d51cc8ac47b309427e57c89483374445618ccb5a90b953ae2f110cc88d133cc0794d4a04340ec81d500a20f010cce2d2843889cd0c1001882ee02d1),
    (128,4096,0x5aa3eb845bc19ca50d9a1230c9542f3938a365efb91a1c986a7b2da813ee93204ae041bd888e8b4c30d0573e8b5060e88ad54e69eae4afb21baad0ae323b65343ba7189728d0712f41611ed4279e35f45b2080707091),
    (47,4096,0x363c9c80c0e08798c216e51bbd61d50513ee88ff969753a5b73855298fd1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_606 : ∀ m ∈ [606,617,618], Handles 0 14617 m :=
  rows_sound (rows := [(606,0,[(128,2048,0xc21d2c5881d0e247f8fb850558223e358a3a6c109cf4356fd099b77c62826d4158b073e828944d9b84475e3afb44fdaacd560c225441c3b665540a409cc63a30b484a15d4dcb82c11e4a3bc9f87e128ce151437b8e471cca14c413881a50d8a03c411882a1),
    (128,4096,0x2b3651c2232efbeb1a4a06a5fcce474e9e131c59c5255e0c08fbced8d52d882a38a9f63ceaac300855588e8dddba1908a9de1c386bbbc938133c9da92e93f35673b9730878e81081122ab2c414d3164d71e9106311d11),
    (40,8192,0x2f4461ea47018f2094005560e58a57bda8e3753722e781)]),
    (617,0,[(128,4096,0x186c00bca06383794a14c068ccc90d608ebe42109960c01c0fd40eb101d80bff805052fa120d8315023d4b748ced0284406c7f8dd284cf08038f7086b195390f229c1e840f98022213a122390c71031d01201830155205b304d5003001d10133050001d7047102a002210100),
    (128,8192,0x2138eaef32890434c98584359766c03479535e2a4f37a2103a68f10a4b5870008d7c8cbc855820af29888d2b242e370a8a9bbf4763039211f109eb0d618003d8589a9d9c493e844e251d00934826e443d42abd0400409c07213),
    (37,4096,0x28bae38353a943a93f7b991704f2647571aee07eb4)]),
    (618,0,[(128,2048,0x25885fb01408cc26c3e2b0413491d128744f6539510d93b680ca862c83742b5405e52f8941204b285687ec82f914f8119096094113182532481913d901240f10505029d18823e90474868d02c20cd034602e10bd21968170810701b2083006081390172),
    (128,4096,0xd108b2844652bf04461ec622ed080e321f144bc861b4b4c2d3e21f74bcf45c044be2ddd2864e525216ba9d5247143ae871121c2245f2201417a40354384866828fc213ee81c4593807a247f40c3245583694503e),
    (37,4096,0x8374b3628c021ad8281ede52ce0432a22c02f3c2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_669 : ∀ m ∈ [669,694,718], Handles 0 14617 m :=
  rows_sound (rows := [(669,0,[(128,2048,0xc5cc358034110323e2cab83fb1b293bed6f13d9169031057e48b0c0cb309a09418008413b35254747fa1181a9205cce229c052b102b2d1690af41e37149a301c84232604878a89881600010cec18b2e1b2655544e988b5033809880e8044504a0064c09c8220),
    (128,4096,0xd49030d5f6d01943029505b972eb05ee284837f2353591cb8a123d6628953fd356801d094b5274000c2824d981a016d02395bef23e050b67e0268744a420065c00b26d5cf23a063c7f307c4115192747f864127818f0aa2),
    (26,4096,0x27e3ecc807c017f336a0c7f2)]),
    (694,0,[(128,2048,0x4b07c9d44419aebf793e0ce0b8ff1ac3c60de09bbb1fe790af8b21b1ea13344d18f993dba194c4195f1a0eac1c7b9853349b20d0d161996333eeca0cad1bf20d23ac7f90f901265a54819861903e66ba47348b810a43fc30982630562074c382882d092e0c0c1108167),
    (128,4096,0x298954f932332957844d46323f832b17528364fdc9a6fed58d641a8cbe07fa0e9b504cf70ff51a30beb26237f01fe4b8f6fba398eb0c3fde18d1107f89b48131ac7bd0a9a2898f511f17e33e6385fcc44df8a78ff2cb162a30d03292d0a01),
    (20,8192,0x377a45793033528415f)]),
    (718,0,[(128,2048,0x7a0ffa0069dd4e39c4e7334645a41118be359d2239c4a0bde378a6974e5198d23112746845c17f30e2500e4e291e1fe600d921831727e6d44cd7c9b0329ce4c14f29aaa724c627a48da8d31fe0ba42419282be100c7b98c1110c6130402180a30df209241618251),
    (128,8192,0x51886acd47864b727e6857008486d2d5e6284158469b444db98637c92273b4fc7f8870c2a3237613410aa807f9aed54fa69603062081d4dfa350cdcba03633e6095a08f8afd4b7663d335798a2aacc2062da1fe38832f919068c0cf25d75),
    (16,4096,0x3983b5fb53b7)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_753 : ∀ m ∈ [753,793,813,837], Handles 0 14617 m :=
  rows_sound (rows := [(753,0,[(128,4096,0x474b40e8128c82c004e930382f79bdc1bf69b9c933b80b2181c187180aee02c10c5a83431c1125d9116800b812390233152408918d2d87910f758d628804052584a9967005818d301044839990348a1106fc8668ff0a1210900dc30cd30a00059305590793056203200230),
    (128,8192,0xf299240702828a2331887f8fcad238449c01ff2c0cc80986802929caa518d6d966ac5208307848467265c23e6e2963fb21dc08a2009b960992f20fc9a0186cb036765de10e84c3940a9632cb29bbc09e8a089545fc122800e660672),
    (9,8192,0x16a2127d5)]),
    (793,0,[(128,4096,0x29e4fce29e3c4e3d511e860bc415d4414df1f5b7dda9451e84fe059f80a39d320ca85d4581511c435c1bc48c5815dc6e480488f929312f419210f2cea13112705de45d23f073c504c5dc0a7dc44488a103c444691f8af9861f0b1103788620850e8350806d03819f003205a303c501b1),
    (128,8192,0xbf086c5769a903d452fd46ae163dd41db50386c6321ed3825eb3644a590f732a2bb0b7a5c93f9a474256e1c4a30813f4da884c85250e3d21fe0d5c4b8092e4c1e489b161f51317449a084c0136798f2c73a93c4156c63f736df29c5144b42dc5),
    (3,1,0x0)]),
    (813,0,[(128,4096,0x43ea8731b64309693c4293c008cd9d492921a0c903bdad0b0f6a9ab590c1a7e8ff0f721d5314201eb23680032b04321a3330e20a091a83389002351b5034a2044514bb2f6505821e420a4312a01c33031300751648040209530ce208c30b2e038300d2023005c002f20280),
    (127,4096,0x32b01f7ad3499fb9dcac86394e41bfd150f9c002f7f2efe040d36312e12b0375d2a99b8971e3068982f5d5a74b4020f83c69066b61470be59e282f1911201701932ab1331fedb48c11d9d2791f33403fa533a85ba6)]),
    (837,3,[(5,64,0x61e8116)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_865 : ∀ m ∈ [865,877,878,910], Handles 0 14617 m :=
  rows_sound (rows := [(865,0,[(128,2048,0xc8426dbfe0c73903240cc4078416abe016c62835193937a4118396a45eb83f1ccc2ca843e89db4101ab844c910a8874ba386084a154403662b1cb10118112c6bba08d895622f6e73506a088672702334431a03320b2e129007805fa04ee1a4c1b88194),
    (119,8192,0x878597e29d242058182687a8213b1089eb8f28367d07a84f3d0e4cc1a4226713e8902f405be6073a2df48536cfc74d7a00d221858410e84ad23d4a29434f6d8756b56b8120d015c49a311c809d0e916521e51)]),
    (877,0,[(128,4096,0x9ba2e7c73cde45f22404c46021f79d5e74168204d5bd4e7a6689cb517723361b6f18f138a4e3c105844d148921e222067c277e43d20c48f6478d093cc52844889f82890430928208b889d88fa95f2970014402070e73024110b40a2902d30041127408d10243064100d40464027200f8),
    (118,8192,0x52541b4f075a97e86dbbd39aa49d74f96a42642da8a6655ade2aff466902b445908239e21e328760048a2cc02c8cc1173f88d80454ce0e40359eac4d085e43c3542aecd02a183b40c3601e0a2b4393644fa2602d6)]),
    (878,0,[(128,2048,0xcb98c12cc324d539bafc3080e662496ab8d334436f05a69e101e6a6f08d8c8dadb95220d54af3ab13122a2a140809e470466f60d8a0a191126e1f842c094b10102b188f9103172642842f286e323221f1c6118ee11582128c62280d10742194403081e1),
    (118,4096,0xae7137e54671cba1fa81f98948858ef17503308194b3aa154ac5ab1b204163c11a71f9d199515611123157d70741b05192c590e14181ac910a81265102194bd1920139851c418919853172d12e95)]),
    (910,0,[(128,4096,0x994df84c6f8c5fa4480cc8a659c423a4f90c4315778d75ecbd4496cd77cd3c250f8cd14cc10c8a24694c16c7f91a88d94806a96fc82398f399c34964181408c618e848b9082c18f3987618418ff17e30a331ab105831a5305b5060309110ba304330a330899054902810213),
    (113,8192,0x694e14270a5328548c584230a99e35f39ab2cc951243d1fe03a33e6f733ee3a3533182d47f8846cbbd278795c1c9b24dcfe662e16aa983b0c37c65b53118991687fa998c42361871fe499328e8802641b3a7e11)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_942 : ∀ m ∈ [942,997,1030,1037], Handles 0 14617 m :=
  rows_sound (rows := [(942,0,[(128,4096,0x53f8bb8bbd20b4989f48900d8088b5697f4745599162d50f65542138d543852ff108176547233141051267434b08f14021119536f7290106b1389d17c7260501b7315720d721670b4521911e3b19b110111281042502d7012111910b95027d006105d508a5060103f50201),
    (109,8192,0x4bc04268a53670f1599295e82ea2b13f1b82e8452f623053a38ac57606467e0b7a55a70f4aa2a055dc2123160d2835454d0e61511d6d8d66ca5cac4a1295a9bf9d7402b017493aa809c2f8a3567)]),
    (997,0,[(128,4096,0xd51a7c150da3bea229a0a6a838d36690f024161829ea9843f043cc3dd2cc90b45bc045b9d77190e049cd0c6288714eb8079e84bd0f3cc20592a84234d18443cc0175c0f043bc8791a590420c4d041e942a81b0826a010c8841893e88298148804200c083b90f04010331017401e1),
    (102,8192,0xb6082a108a2824e16a8234ed03eb62c21009294e9c9a843c2175093a0b3b8a758fe62a9e42c6203b4030e22eca489228684e854a4a71a8982944a38a4f8a2e02119452a23fd34021da8)]),
    (1030,0,[(128,4096,0x72235aa126a308f3928905e543f323b70cf91501fe086206e3fd6d8dd2c4fa046ba539e5aecc900cb98c37d428d51553f9d4996d489b287b99cd9922494199a64815985615f25670eb107c1240311931e7d0d4305c306530b85142303e307070703052307030795034302590319),
    (99,8192,0x3502f8835d29c95a5f4c6fd97345aa23344b4642b96231a3050f93565ab725ab353fc945dc1d12e72364e95f5361a470af9aacd8be69fd122128af8df8419c8a83fc45e4fd05821487)]),
    (1037,0,[(128,4096,0x289c5fbcc1a18b305b909101de34206884b4ca5a41bcd168925e875e0ee5016f01f459a0c46d099081900b6617e990ec14fd40a04b9c05c07fa40286398b3899d083c1986892790ea101f0008b854003e90f0f5109a30c2108c804e20bf807910bb701be04c302e303210090),
    (98,8192,0xcec820e0e1058ec93144a47043ce3b64fa169232c04097800b912ce41fb01cd1203f5315b2b35075203a12468b91e602aea19613b4181f60b8201b850b71927e560206d4a)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_1038 : ∀ m ∈ [1038,1073,1129,1178], Handles 0 14617 m :=
  rows_sound (rows := [(1038,0,[(128,4096,0x14b897b19f19a717915c759635356539f72b516b770c275b87128111fb1fb15df125723e4c64fcbb54ad54ca4bf89ed92ab82b291108928909a86a38e891f1e35170101750e9118211225152122eb02f127951e95203500e71ce108f109b70481026105fd0ab10815041702750021),
    (98,8192,0x1182141b17f7ba28693478a47dec026f877de2c251d908a69cb6d7dc2f85246a26157bf2bbcddd7a249d27e85d10272805c5192ebbe1114381d04b08e8b575f40898c4544e6545)]),
    (1073,0,[(128,4096,0x691144504d313320022345858a334c034df419da42b000b138431a82344113a1332029b406f32d0309225c971315286221b138f60c811ec216d525c1122416a41274347114000b320ef31be226501d100a9109b008120fa513f104b30fc00602044005c20750043201e5),
    (94,8192,0x32e040486e3cb5048994422c26ed605168b6c84c02056517bbba2e845662cbe460b401b4ce3206ea04ad11bc8967a47c8019998545cff0a5f3a0a380bcb019a665c7)]),
    (1129,0,[(128,2048,0x3613ddd42a08b978b95c7691596f5105e1826d097a3952ef1886620271a1a23053768dac8666863d1784c44f945d44fcb94d044a24591d20b067798c7a4c1f8838a21666b4cc1883d11bd03f100d8ff03083624ba1836104480cd02d60ac107801de827081e8),
    (89,8192,0x2c1465a5052905f64bd8265d88268b116a18a43c8ec73d208885572b90b608575488ca717283bf105422048103050648c1a4e377a1861013e840022c710b893f)]),
    (1178,0,[(128,4096,0x29139381855e879b80219aa4804623d514fd8f9c97b120748f7a039d099f0d2d963506dc8b92853c885894d110ed1123962480cd83d09200851305b0901d06288afd0bd8a78575158e187a03394f23740072008615a4173608f6016400b600c2063203120356045204460172),
    (84,8192,0x18fc835e9347214131e38947f42d5218420a3a08448488c2b4127de910c4c3146f3305fd8408c081269040aad0ce44571a40ba192d8c4c4c432)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_1198 : ∀ m ∈ [1198,1213,1297,1334,1417], Handles 0 14617 m :=
  rows_sound (rows := [(1198,0,[(128,2048,0x3c99e1e1febbc571b9f95440f198666081694aca31a49099ac2be82a5ee9f673fe06fc891cba359c2754c2339f43c2e6f7e4db8ff06facf47f9ab38f6205e60e8ff7222ca0590c8e8933e61ea43999ee338121a84e8982b2be40dc4415f028603541f95f086e18442018163),
    (82,4096,0x1f822314f0c06422eae46eb4231257c4314170d0407fd0915f14223fa9c267c731332a537313a003432762e3fdfc1c600c79e41b48f8201c061ae90ff)]),
    (1213,0,[(128,4096,0x3272df5d08bfe29b746cc77dbb5183e15268ac8d2c05da2de3d45b44b6dc6c07fbcac037ea5321881ff114142921e936e07547f283a267c6628dedc0787f87d8930c1ad48ca88d20153480c08a0906d980ba078186ab8e308c820f3d0ce13f01e101f7099a0ad4036608130567029d03c3),
    (81,8192,0x126671041367f2ed5003ee92313918ff20a1b87843902539a7351cf31539c1c5be0846227e54993ac0896dc072e48fc01d52849c2dc21c927e0bd1)]),
    (1297,0,[(128,4096,0x11d10cf013e71b96984760c21da150f18c46957d6c9096c1ff1062df2084280ea904ce65c24ec2ea0e39021bee8c8e3f423e40aaac1e14a63065b489643c348c2be84ecc28cb791ed16ad1a408cfa05d084fb91f8823b80a206490f06510f93033208ca05f10062088101b50021),
    (74,4096,0x202c4948b7dadbbc05cccbd2808a81fabd68088829cc214cb5aa6083aa5a1d01521e64cc23429ba9eeabb2bc5243093f3a5a)]),
    (1334,0,[(128,4096,0x66354d44a30407c64284674ced0e172cca1484055d1c51447ddc1c14fe542b84099c1c84a587f955b8cb097c9b548b43b864980a18858a530a5f881d88bd181988d51847d8142850983188ba881648ac082d3863884fc8790ff01a1111306d1058103c10143017103c50371),
    (71,4096,0x1ba8423549e87f68e93caf87caa54995888b1dd2de89a98c78e9a0a0808e793f829509b329651203019732eb20b163a1)]),
    (1417,0,[(128,4096,0xbb6f332a955a90af66e6478e28c43c9b5e6c4457cc34107ec01d5cec5404c55b461f28bf45a3655d507089fa5de9920aca01f35106c1e139fb1a95a212204808e59873b13e316d09aba0f010f2f4b0204036c132120721c6104e417700a91068d052703cd06910032042203c8),
    (65,8192,0x9990579208f6941c309544e9314245b0c00dd75479242c41ec4a7412973b9f114f4018c61fb3add5c19229662)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_1453 : ∀ m ∈ [1453,1457,1497,1537,1549], Handles 0 14617 m :=
  rows_sound (rows := [(1453,0,[(128,4096,0xd7793e4729816a912a4d9a806ac41d764fe03db33e5be87c82dc243de649e6c8084ae2664eb40884641ec6fd2fce7a6099f6037248135d25e5e866448a51478d66ba2081a2c2e39644262417422e43c87d09620a5f072185a89f8f650f3a09608330ff00f9027302c101270854022102d0),
    (63,8192,0x73a8918e26070f19034848462fa21ff01645d78958dd834ea4ba15d91f0a3b8c2517ca05f8a3b5d8c794fa9863ba)]),
    (1457,0,[(128,4096,0x18b15965078044315fbd80f7aaa600e70054151226e520c7671191615f13460121d222b34793197274b039e1649268064c3159391cbb4fa207a013370cc333e01be1320029f2125225e22bb3285020e212d10ec20e9213900da402850895033306600273023002640090),
    (62,4096,0x6141a238c5603047a764739367506c16bf70421411b568c3d0c1f12565f714723e97a09142f31232)]),
    (1497,0,[(128,4096,0x63bbaf3906d3694658f07ca8359529ce8f5293a52ad625938f3b26201f121fc00df0079217f5133010c000b608501b12275300e228d558a04966286802c2104511e335e205f83b651408046001d6152019f30b960b62125901d304320af807c301690a03080002f00283),
    (60,8192,0x3acf8a1128ae58c7990f2034067b13083606980b8ca511000f908fd89cec1a254c3001488f2d85b70)]),
    (1537,0,[(128,4096,0x2e769dc84319021d5264cfcd89d440de2031cbbfd96f04139efaea25805f68ee429d1aa6e27ecc780241b22a66690aa5729b6e6c4ea2c825e3fc0ad0984438509da0b3900d88f96fd0258891883b51518084081fa027011993f13ec0cc204b507b0039e01220c640961030905f102d3),
    (57,8192,0x55c49ab20ff087911c0ca28bb5a308525741c2ce7a1e29708d1a93fa813f16d249861077420788)]),
    (1549,0,[(128,4096,0x3f609c39ffac25b913be78e207a85b4e11f4418878c47ced02060466ccfce00231418c206d19f13b37e5ac3fcd7557a902e90b88418d0e3655188aa413b1ce18b78dc9850d01251002042092f8927c8f7b88420e010f20f70ed50114077105640c0605730c610e7002010144018703e10454),
    (57,8192,0x25b62e52915f50690d35d6a1760931b810db5c209f165f3a4a90546e81f55d31818c4dc884e3e)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_1653 : ∀ m ∈ [1653,1717,1729,1773,1870,1885], Handles 0 14617 m :=
  rows_sound (rows := [(1653,0,[(128,4096,0xf8a13489f9c12b31f020f995c04a06a2e85651016a9552c19ac0acc84c5877cafaed99f2a8b090c597f7d250c2200804cc510035bd82c024e520b53109606a804302c3243d305e309181b262d5611921ed219a0091501c0203e12131105062c0e950af00a320222044000a500e6),
    (51,8192,0x9a1196f6d7f8a25de1f8db6118716af55013480b25504c57d3fc495b34b113298023842300)]),
    (1717,0,[(128,4096,0x9fcc3aaa14d7a3a77dab0451b4dab2e038dda1a39e0dec582720c0372208341c944f8ea1421f8a582045e253342b8012667c089c33d09fd9848866f02f447c813ec7f83f098ac0108ff19243a71288a2cd5122d0c3812091b9311720cc3124a126304820ba708fa069a066401b10205),
    (47,4096,0x137dab814e94ed396d71cd249cf37a8d273a07b509300b9126f48d516bc7)]),
    (1729,0,[(128,4096,0x2d253a125c485b211a036016e5715f51d215bf118727e4b7a576a6de8c5a03baedb22726e9202d87cdfa812c433c4fc2b9954a043109c8540b55d448a04535442c42884631107441ec40d0406049ad029c9f8992024a0948851087d384890f0df108d0048400c206d401b1014100d0),
    (47,4096,0x27c1e9e129727bb40ba508a417713e17c302750155be1ad4036053776064)]),
    (1773,3,[(3,128,0x1249f1990)]),
    (1870,0,[(128,4096,0x3a4cde8e64ea407a68e67190c9b8f406634452e07fcc6cb788bb5192b184895f29037b7170530171fe3b1225a6f4b24803fdae8d2a1ca324274d6c0d0ae5008c91d48edcc354a44c214df8473982085dc8b6095548bc982c28e608ab98b60815a81d8ff0d930063064104830513034102a7),
    (40,4096,0x3b5c59f17ec8f088d8b8470dc6405b547fa0f2b00eeaca7fcb33511d)]),
    (1885,0,[(128,4096,0x3cb28b412be870fe645440a09fad63b55b393202d5049bb8ba2f588230c404e326642b2a0b1c59100b465ca21edc0812e8bc75201f4cf8fd92f0b451e10986af4a6443c68490a447990a28515940fc44f8df895a0f3013613f21510a9705ea05b703f10ae4055104e307510c3002f704b604b80040),
    (39,8192,0x241d94ed11b8c3f413469a0fd0c12022867d5a40215a046ca2a)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_2002 : ∀ m ∈ [2002,2077,2293,2418,2437,2542], Handles 0 14617 m :=
  rows_sound (rows := [(2002,0,[(128,4096,0x495a5396125e13760b1c3913405315e11e0a574b210b074306230f9328a4405317aa0a5d1e3a0cf926023eda2db30cae39841149ef0468553642a31e39ec3e0cabac830c84e43c3a186ea0e1580e180f509de879c8784d10123099b06fb0b490f064c013a04c608e40ac20192016400e2),
    (34,4096,0x72a2691689e41cf61f8cc5e4aa86fc72be36f7b672a2)]),
    (2077,0,[(128,4096,0x43c73a5060c8fab68bb7507fa342be8388469c759030a3d828c78bae5cd15af639e48c7aa13f90f94d1891c3684168156021e51c5bc3884f9ed385d99c497d009c46318d0502544af04594828d0b960180c2b88786988c8b916d11413f1205021016b50c6404610a5302a706c902c40070),
    (31,8192,0x6bb805644a8cae1227e4c5c10ebc0ee401a8bc94beae021e9f9a)]),
    (2293,0,[(128,4096,0x3bed197cb7a7ca0aba4ec0ff746aebe19ff82a0592131e0a2d6a24fe11803204a2c9dc64341dd3584b14f6d19bb439c4931cb4e80fc9f94db8ce511a300a986912f02d017a29e1ca270e063c820643c538453648104c5a8329c86041c8c09a87f8878bb080da0319042203c502a11f0750023a0172),
    (24,4096,0x4c0179ba93980a7a75f46f31a124)]),
    (2418,0,[(128,4096,0x9302d742a502a85ef4824614e242a8e294289e729f3263f8cba29e66c896443e2e0992d139487bdfa1f39185c334a375512913cd735e91b610f3ff455aa63f25fd411d201b205420b68132a05fa0bf41e98236400c2129205420f340b420984078209b20bf4095208680272009402d8),
    (20,4096,0xbbe45872f6649ed4a9b222a843da)]),
    (2437,0,[(128,4096,0xbf6ff7423248daa78eae0fc20254e96885d465090563a38e8e44fc6dc423588ca8b7ccc6c43f3989c1b045d11445c87bc2d18c0ff58d21e1aa437249ae674524446fc91dc9848f82bb86fa106a08be8b6086cd07422f1c502ee12c4c07311e630d310d8309710664099501b9048400a10146),
    (19,8192,0x72631bee28a2307a4302893333ed3b0)]),
    (2542,0,[(128,4096,0x2a79a0a8ff793334c535b38e3571b70bb9d7690e2117d1ffa49b274e2d326446d9f2c6f2212644a64e66a3aa7e2a5fd66d4a3b02abfa24260f865e4643564d6e164276ae224e69e23ae57cfac7f81ec9fa189b18ec4935b827a82018438ff06170463039312a10ac90617067b01190151),
    (16,8192,0x3aeebfdde20b21b723e4c41feaf03)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_2605 : ∀ m ∈ [2605,2657,3385,3658,4349,4405,4678,4953], Handles 0 14617 m :=
  rows_sound (rows := [(2605,0,[(128,4096,0x7fd6d18a385b4740f7708a2021d3a61141220d22c4e9a23ebc60be5a244b95e13f26123e5286c6af11267c835034902ac92840484b78a40860181c985c88e9217588ca5106daa1b075ea41d1e390f24f29e65e816e43c3fc46b50404b786838ded004a03f11f051707ea068409b400f1048801f0),
    (14,4096,0xdcb0bca1aa47384161d4a9b6)]),
    (2657,0,[(128,8192,0x1069200a98bd5450864b0300912928997c87f300fc5a3dcc7348050456a10bb944fa042a33508116845f8664d44bd08a9d8c8442fb5074d0751488e607602c698b9e81080331027790d3446a2c0b71fe01621c6983d081ba413611583894881da401900461841dc0b240250057a01cc40ae60070),
    (13,4096,0x5cd3eff677214db2d485a631)]),
    (3385,0,[(125,8192,0x4dd0180859282268a5d02336ea0d0a343a078481800c4e82f131c488bd1daf4801e15014114c8761413b60838847c8782ac94124fc0ee4fce8901a447e2e223c0202d2801e02b872c8981a4010e00b1201538962c6ae2159311b887ea827043c348c04e30a530449006420d1a06b880cdc02880252)]),
    (3658,0,[(120,8192,0x2de14f92f222018e0cc96a23e9136a18504c301c20c331e18c8cc8e165ee92f0aba21b99028810b60ad701ff835c53cc8682e9c159a14098704c646e3f21011886aac64662d5b011187fb4391607592f1552087586aac15d2026203118176c1992080203dd827cc0e0c072e001980c280362)]),
    (4349,0,[(110,4096,0x24722c6d7339f1d89b8d3a69ab780fce1f44a9a402e8246712943c30247f1d198ca92ec92f3ac727330de5361c09420e120b241a9165c61f92160009333a7715a03ef105a01a462913013101500981042308f103f004f008a2057300d3)]),
    (4405,0,[(109,4096,0x2dc68f4b25276a48238d045f809d65712f98c10f9155861d9241fe097243925d063d04298d8bf924a40fd0acaaffa061d31da130a1e7d1b310f1b9c1b1753710b7203c12615085716b60e641e5104b00b61069007d113b303cd0e46009704b10285)]),
    (4678,0,[(106,4096,0x13e45bdcafd185ad391f9cd3868b8ac356e1ff80226c52ad071c6625d271c64ec74e920946adc3fe5e5e474af85c9a5598e4986e1bf5d7327494f071652be1e220cea8308fc3ddc6507f95ce91415f115716c30313100919f70c3300730463098301610185)]),
    (4953,0,[(103,4096,0x2d0a4e5dacfefa84c1e82354a824aff312b179152942210c7005905b0152059877044336e19a90208700a410f2baa83e4a9d910f4108a801ba90d02d818c7606ed8fd18ec80f6c8bc102214f0c5001c0137303830679058501160172)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g0_5317 : ∀ m ∈ [5317,5538,5713,6490,7386,7534,12721,13513,14617], Handles 0 14617 m :=
  rows_sound (rows := [(5317,0,[(99,4096,0xeee756caddd7960014617ec2ded57381e4fcd750fc6a0aee242052b9a9bf90f596ac8b73c6392f1162660f319e16f227ef4967f8241a091e859ce57a27144bc0fccf94316f453010a1288c073d1bfc0ead0b431aea02f410dd006104e007dd0165)]),
    (5538,0,[(97,4096,0x82f03a6947641c692ee832f02ca470e8474445043c6a48bfe2afe933a0af8959d2aa88f850ad4a78f61415f0fa406c51cc51a77289c0d49071a0949256907210f0e3416521ad80aa206f402d213e40de207d80b0405a40488)]),
    (5713,0,[(96,8192,0x34be83a0138c878f5d08d1450fa648091b848e48ccc138050f78130824992de1bf2de6ba45e8c41079a866487857c487f406727e03b11bc394c480cd409cd2dd695a985bf237b804c20585c24d80cb405638595036c813b406a800e9c03dc01f3)]),
    (6490,0,[(90,8192,0x16ef16b9824da75831713224ac25984f618f625b26819cd8c1e56012e12a1057b806a20a130f1d832085c0c1251cf198f13850464c10125e20561df12f07d511b184a180cac19112f134e050880d98037405f10f04730185809240114)]),
    (7386,0,[(84,4096,0x1a921eda941428977065e43c3f8a7cffa68d712f10cc11f4c06f244a54a1210c403c500c22be7151201991d2c03b916550f1f100516240e091b6107cc0a696f0bfe09b20a5400b210ea0cb207a20094)]),
    (7534,0,[(83,8192,0x1ca3cc7941a0669a137315f752381d88fa981cdec3fc63260ee90628ff1e538936443e601054aa882984206a3cdd2c348fccc67462a751d5c9348454877c58b2283308898371c0a321122be07b309298118411ce00c5)]),
    (12721,0,[(64,8192,0x405fa3172480127190f2bc9af02eb835906d881e0213510f02718c868c2521fe201380dfb44b62492226fe84c943b2244a608d40684c22220dd408ab8061012820462)]),
    (13513,0,[(62,8192,0x456dc08a282e379e4bd4918e943734280881f34e8282c7306e213b0878b990a9863b4205890fd5006082cd00c088c7043362270d0934005481fe80b480320ff)]),
    (14617,0,[(59,4096,0x158140f003186feee06f40d05045dc159e8a2cdf740c904a2104bd4f559440878722a52222d085c885ba0d2203709080072488410f104408450b1100b2)])]) (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem hs0_0 : ∀ m ∈ bad0, Handles 0 14617 m :=
  (handle_append (handle_append (handle_append (handle_append (handle_append h0_1 (handle_append h0_5 h0_6)) (handle_append (handle_append h0_13 h0_14) (handle_append h0_17 g0_25))) (handle_append (handle_append h0_29 (handle_append h0_30 h0_37)) (handle_append (handle_append h0_42 g0_45) (handle_append h0_46 g0_49)))) (handle_append (handle_append (handle_append g0_57 (handle_append g0_65 g0_70)) (handle_append (handle_append g0_77 g0_85) (handle_append g0_86 g0_93))) (handle_append (handle_append g0_113 (handle_append g0_118 g0_133)) (handle_append (handle_append g0_138 g0_141) (handle_append g0_142 g0_154))))) (handle_append (handle_append (handle_append (handle_append g0_157 (handle_append g0_158 g0_185)) (handle_append (handle_append g0_190 g0_193) (handle_append g0_197 g0_229))) (handle_append (handle_append g0_237 (handle_append g0_265 g0_282)) (handle_append (handle_append g0_353 g0_366) (handle_append g0_418 g0_429)))) (handle_append (handle_append (handle_append g0_497 (handle_append g0_565 g0_606)) (handle_append (handle_append g0_669 g0_753) (handle_append g0_865 g0_942))) (handle_append (handle_append g0_1038 (handle_append g0_1198 g0_1453)) (handle_append (handle_append g0_1653 g0_2002) (handle_append g0_2605 g0_5317))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_1 : SmallSpan 0 bad0 1 1024 :=
  small_rounds_sound (xs := [(128,0x810000800c20810c10800400c10c00c00c20410400810000800810800c0040082041081040081080000040041040080000041040040000040000),
    (128,0x811410801431411401400c10410400c00001420c10810c01010800821001010c21000400810800c10c20410c00401030c11010000811011001000801020810400800c10c0041040100),
    (128,0x1431421440410400c11410000c01400c21410811401020c10800c01830820401431441021000810c20801821011031001410410c10401401410c00001801031020810c10c00801010820401420c2),
    (128,0x1450810c21440801420c11820c00401411401841031811821010811800801001811c11800411c00401421010c10001c31850c01041411830c21401840800c11020c01811030400821801811011801c00811000800c2),
    (128,0x411810401431851800001841c30c11010c01001421c11c20811431c00c20801c12011c01400c10400c01020821821411402030811010801811c31001821800410402021811c40000c11011421000c01c11831c0200),
    (128,0x2031021421c40811440801411011401820411000400c22012410001812412402401801c51820c01011841001c21810811802430800c21c11431411c20400c11400c02421c11c02011452041c62000811820802401031c3204100),
    (128,0xc11410c02442811402801c11041c00811830801c72051841010411c40401001030c20002012432022001830c11022822010c02002411011002402412442400801811c21801c30402441410c11c10c01402071c0082183),
    (128,0x2012452002c30c11030c01412831c20821401431c62c20811c10802812851c01422800411010402c01411000000c21c12021c01822032432840c12011020c01832002021801010811001c32010802002042410c20401812401801c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_1025 : SmallSpan 0 bad0 1025 1024 :=
  small_rounds_sound (xs := [(128,0x1c71421821c30c12c40c01031811411802431402c41c20812410801021852402421c10412820401c02411830001001412811401441032802c21c10c11c02022c10c02c02842031812440811011801000802022470400c2142),
    (128,0xc12c10c02432852c00821411813011801400813000802421431022482c40412040402411851010002401c31002420c21411402822412032400c12851840c01c12441c02801450811811010801001801832012060402c12002c0300),
    (128,0x2811412801c30811400802c13032c52c22c00411840401c22c12420001012872881421003012413001c01412401402451030c12421440c01c22032411822400811c12c31c00801011811002022450402821832c20c22012812c7280200),
    (128,0x411020402431433030001842011012002481c71001420c23031c13061411c01400c11033013020c02053003422833010813001823410803401011000401451432041802832020c22811832442862800c12010c02032000822c2),
    (128,0x2010c22003442c32441c11410c11401c01030c02c22041c32412c80812c12402c00802051821c23011010401003001c11811c03822411802403412c92822043400c11c40c03802832810822013452801822000810801401811c3180),
    (128,0x2c30812882891c30801022412492c20401013841001c52c13022c01811c11431c01801453011c63860c13000c0183142082282301300103081141080281283140382280041381040102381380000304143285202101281243280100),
    (128,0x2431810c21431c11801c02030c12c50c03023492830821422412403010811030803002821821400412c40402001812810003c32032802483411431013423402451002020c23411c23403812013042003801411c11400c01031c0244242),
    (128,0x2411412401c404114004038730320100010218120018034a3472863021011432441003010c23003053433831421c22450c12822c31410c01401c12813822801c03411833400801853811021441c30403c22c11012411002c03c12403c0303)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_2049 : SmallSpan 0 bad0 2049 1024 :=
  small_rounds_sound (xs := [(128,0x2032811043433852801420c12831c22020c014124714034220108120024334308038434128138a2800401851443422421012c21001823412043402413052c10c22402c32c03821800c10c04023812033803c12851422423c0081344080400),
    (128,0x34b3422482c31011003461c33412063c74053400c22c21c71811c21430c11800c02c11c13821c02c02433c34041420813810803091833802421410413c20401402412830002452493c13c22011813c01802003c11013c0301401100400300),
    (128,0x812c10803c42432c01030411410403823051400004043832021823812413032403801812011801014072003041003810c238028238d3441043c12030c11423c03030c01862801412861400811033433020802013c52001c0301040300387),
    (128,0x2c13812c03864453801040c12821420c02034442841841410811403011030802023003031c13860402011c02001834034023022431011441001c63014013001822814002802424014414001810c14400c01803432c20822401c11c0383),
    (128,0x1012861001443c32434043c11851820c23c01c33433c20c11810c04023c11803c04834092411844010812400804001453412c44820413400401411830001404413834404802c31021822023411c434040b181101180201285100204200),
    (128,0x3c114100038d1831402c43412432c12863403432c01822844432022421011813041801002412012404863412003402834410c14403822c10c02c03073493453080811411841400801033022842814050402022802c93011021c02013002003c2),
    (128,0x3410813404c31410801404411031c24420404493c41864c24411c14404813831c030448010144a1004c02073c33823002832050c21823812c43801c60c13c20c01813451430821802813c12803430813c00802411c11421c0240041484040342),
    (128,0x1c31810821433031802824c60814c10803062814c02801420412410402c33012400001413c31c52481401832c73862c24451023c244424340b1822c13c11013c02c01811001800c23433494442012414872402002473c53420c03471c3142442)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_3073 : SmallSpan 0 bad0 3073 1024 :=
  small_rounds_sound (xs := [(128,0x1812c11801c43892c02423411430c14043402410c02403842c340214208124730434a0801414011404471030404441c22c130a2c02823053031021c14014424001c01011831002802014412003814094400c23803833013462050c13000c03cd),
    (128,0x30528144c4432012802004844073823841820c13070c04421853810821811c33804841800813ca0804402452c41c22420411420404821c13c30002413811413802404c31404824803013c23001024812034804c14053c11824c04c13c04c0100),
    (128,0x1831023022c33815043802033011013004c74831003c40c21814811802022054804820c11433422420c04812844802002410812403cf0803c24031415011400403c15003c018440f1c22c24022034881023462c11c12c04011011c0100400),
    (128,0x4812454805432034032c21c11013c91001c02c11832c05424c14024c02812013032002800c14010c05404034000822c51851814c63820811800803072833013043810413000403802452420002c41c11031c01412812412801403c5240382487),
    (128,0x1c11411c04435411405402412814062802401833c42064424852892441011c72031821004430c24401813c31804832430c14423431430c04064494412014400814092001420802413c124048114104014048010344e4823402c31843861c2),
    (128,0x1033422043054414c44403c14473411023c02c33402c84041011c110044b5451c02c21833432820c24c72c11442c04030c12810c01824c32800823033414c13401810814c00801801c35022ca4010413cb040400283501000301489500542300),
    (128,0x3853021c25442831031841411c13011c014014530028220440324138438128124028038030b10140250130310018250040144a4005821813441800c12874423820c03011c43005803810813802014430801422003453091c60401411c31403c2),
    (128,0x1412c11401c32412c02404413455415424404435401021c254158154054b1015801001c12033c13441c04413c044034a5094462022820c13040c02c62011822002814832443c22800811810801433c11803c0504041445040205481243000142)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_4097 : SmallSpan 0 bad0 4097 1024 :=
  small_rounds_sound (xs := [(128,0x4c548144e2433414803401033051411843021c11401c02421455454c43014812044803001833823042402812c42801004c33811824444033802443871810c11802c84450c04025074c12024c00814015434000803012013005472c9040242442),
    (128,0x1411403c44011c34002c12414852402c03813433801845031c22c45011012c71005003071c15023052031c00c23c25013415005c30c13400c03c15832820823c02014832005c20812810801813432804841800414820405c01c3384000303),
    (128,0x4415414402053cb5401c21415835823c21401c15101c02c53c15813c04814055805c24805811015805055c11005c00c22814022803823474040c11814011800c01c74003843801430815862024030801044c1243285142040383344402200),
    (128,0x1032c22421c33015043005082412c12404c74c32c03821c21014891003433815033801c15895850c21c04c11834c03420c15020c01442c32880823415035014ca3400815000804844431815022810411800402805015420003c71c35835c4142),
    (128,0x3431411c22435851404423031c134a1c01024414834402423412c53401011832045841003c10c23c02403831823002810c12805821810c01806034833822440811432475820803c73814824015810405804004812014805c0141200140600),
    (128,0x2875811024c32415802402c11011c21002c05812845804c230b1c10c23c45871c06024c10c16010c04c06016006002453453422021820813c80805032013412001810413400401802852810005022c12802c03c11c31423c43c0443484306500),
    (128,0x1c11021c04094433035864845451013423c71831004420c23412413404412404400c14893015440c01813001802033cb0812064821430802443c654354110404060554014248034740254220114160414020054140154048a5834002422c2),
    (128,0x3012c130034458b2c00c21c15413065401c00c11830c06042035050825812c93c44025800811820804864013484003420411810402824451800003414c34062c23401852444c82802c13c22c060140d1034446004c13c14c01406073c01843cd)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_5121 : SmallSpan 0 bad0 5121 1024 :=
  small_rounds_sound (xs := [(128,0x4c10c24c04055c12045c02414430c11822403410c03401c518164118008128164028008044144a4405853c10403c04881c72021425432492474ca40314120114048d1032004845423033814c64024473801025415432c2302540101184100400),
    (128,0x4835410824c42035403465880813c90801824032832022450416050401812011430001802c32823883054014004c25832812c23c31c32805c44c12c11412c04c03c51401c23c25814425801021c16031c03c11454414c23c03434405c2100),
    (128,0x1810811806443410803405c128130128004060d3005c24845875021422025c11c45c03831415011402011035006022002433ca2c63826011c36006413032852426401015431003802411c22404812872c80c24803011c13002c00c11c00c0183),
    (128,0x6411810001432011802005414035064825403813c43801424813054802811c31032c22804016094001402c13c32c054a4c91021845821c12431c02c61451012845815831005801833c13065c33433c05820c12832411820c05812405805c2),
    (128,0x3c32022441c41412c41405031032013c24476492004424043c15c13c05024415c04401013821005013034831c65002413812405445033803021c10c12c10c01c03012c03002846434814844010814800804003c7641642647041640040542),
    (128,0x3811413806c364d1402c26416833411c26402c13402c06c21c12051c010114568740e1006810c26806c01834432c82425410c15405054450c018224128344250a2401815c41800802454412823021430404445042814852803013055c3142300),
    (128,0x1014891002c33c15033c01845811c258038224154c2402c20c11c10c03815091c00823805c35015462c00815000806032034025c21820413440404085c140100018138940050218020130a2006015013435006004091423825482c32c74c6642),
    (128,0x5491c66024444013c34000c16012426000c06434c31822045430814084431810801803ce3433c15420406413c06404425414c15406062814c02804413413013404401413001403841034055d02013c35045cc2005833461026052431c33c2383)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_6145 : SmallSpan 0 bad0 6145 1024 :=
  small_rounds_sound (xs := [(128,0x812c10801442872c03c84030411820405026c748300054548f1812025014051806465002015c12004015c35c02864003834813462821854805c21411c34c53821405c12445c02803811023805434033c41843411c11011c03401451004020c2),
    (128,0x1435413064c33435402823c14c52c51423c02815842804c21412021403013414c83403003052014c44c054120054054d4c95c54446821012471007034c35823046816c32c30c26804435814c27020c15800c01c14c12c24c01c06c11836c0700),
    (128,0x40d6c16c25c35816c05801036c11416c04827011407005c22c32814812472801c24805033422c25c01c15441c01002c13412c02434033405c26035010c15007065c10c05c02425912c6182081401204400080181542180240283040544600),
    (128,0x3054c23c42c41011c31004412434c16444406014c06001843c31c22422c30c15470c03832411c12404854c31c02042c208160a08038250d1444c22c10416820402c04c16c30003803016813001815836802021806c36c24c8289201283200483),
    (128,0x6814816807432c14802c00c11835c26c20c05033c45467426c10816c07014090805027001812411800405012405006ca4011c54005435453031042034813c24805c73434cc6045421413c11402021033c0342541645301244540341300340200),
    (128,0x4072c23c26430413c70407463c12c10005472032c03026426851811861433011803006416435824066402014842001426c55816423445895802c41416413066401401c34834c87046831026c42812c32441c22804851016825011c11001c0500),
    (128,0x6816c26803c34832031425c14016c14005c01416c01403c22812022803024815434803c13c52011023c01c72007423001017411001c37417407407072435410c260220554060c1c20c14410c060154944008260024148d2401c00811830805ca),
    (128,0x6011416002894411404404844c12824c010234b6844865c56852811c21012c32801841001c14011c070e1454002c23c55830c13824822c10c02c01c63813413800815cf3401820805816815805c31810401802414034456822401437445885c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_7169 : SmallSpan 0 bad0 7169 1024 :=
  small_rounds_sound (xs := [(128,0x3412863404432436047046c10c11c20c06c058b4c30824426051c11c67020811c00804414c54c22044400411440407006874c10001827014c07002c12036014c42c03c16003c018060334520238130140430038020114220070a449283442103),
    (128,0x2c10812c030a7070801823413812423800401814081802045832415011432406425002071c55827866413486402035814cd5806821413031405871034c53886812811c42806803433021022017056544822001013011003854813004806c2),
    (128,0x2031813861435c11805c04c13822024c03c17843c01422013812006025433806041414437015861401857005426001c310244228254154b5404034411014402816451006022801c17811c04026017806000c13835822c20c0183243644400),
    (128,0x6432024843c32817872805084472016423021012001003c264160a6403015c54440c23005096824823c00c11840c01c24816814804c46836802421c108138d0801c024118324064d0414420404c36817040006044454412c66c83c34405c24c2),
    (128,0x7452814422441c12801c05844410c14407025410c05404841834022c20814c15044c00802c14012c03054050403822421813411805823813403802411436857422403457071045807415027404812832036084801415011407c0103500282303),
    (128,0x4170a0402c350114400038440f5c23041822495074c62c27475c15c41812035c069418030378a1862c05452842025425c31423023822016042005413011413005404071405443805c140d5c01021c36034c46c14432822c46c05433441c2100),
    (128,0x60370214264434530440a2031417011406c71037007445ca6014816002025054801025462817422802011013c310020030b7414023093437400c26414013014006400c13000c01842433c10822c43413c03405c90811c10802477c11c07c0183),
    (128,0x3c13813c05531c33804444c15c31016064c03851001c20c25c97055c22811c16c31c02805c14855c00c02c34c84424031830814063434410804406872856c11820402c16c02c03421812421804014c17034c0400143241284340381240380387)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_8193 : SmallSpan 0 bad0 8193 1024 :=
  small_rounds_sound (xs := [(128,0x4013c94007430812c40801c13416423401c00411830407422416410001445036404827415811825807404814434806ca2491813c47825011805008035c52c11867816412c06407803c344164c8022014402001412873823c2140301307300800),
    (128,0x3833423466c36816036802416053413822406473401426c238160238044b1412031406c11036016046c06c360050658324520210248254f5036c23031012011004816c12006c04804035020c258150548f3065800c15010c0301703500082300),
    (128,0x2011412005443c31403024417437413864403017403002451c35c27421013c18043c01007415c17404867835c01845421c10c11c06821450c07825417c37c254a5407813cb7800802477c17c22436830401821c67c18017c0585181800180242),
    (128,0xc14810c03864034800821843433016d65020813000804452051c13425010411c00405003413c10003852413c024048840970220418248374478658858370128818170370048218020354a5824434817434802c15811425802c0701284700442),
    (128,0x4435412c23431815401804032c12422c07821435c85443424412414407814872401427804c31c53823401414841404003813c53808432833045427c14c16094c07c054148354084210170510020128130328020080148280084064b1c3244600),
    (128,0x6c12c16c07865832c03c41412015452001405473835826077c71023027015814875807003011013007857091003c20c24453811c22823c13803c00c11c15c91c00c01455432862803850816423441830804884c1641542640040545243182783),
    (128,0x6837812061c30c17800c05841c72c50823026051845861c20816020803012435038443000416010401c030b6000003c28035026c45822412472403c13055018023c060350084258080118180014384118084048c2032c26c27c7601384600142),
    (128,0x2c34c218224374540471a1c61814c118048e2854c03842422c15c12c044c5455c01042416413426402403837842846831413411407891033403827075c34018066823814003803044492025c26811016041006805c12015c050a281200280303)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_9217 : SmallSpan 0 bad0 9217 1024 :=
  small_rounds_sound (xs := [(128,0x3c55813044447c35802022c14831412c62c020114020078b3034c54821027c17047c03834815c54801011c32836c21003010c23003826c17036c04416450c13c24401c10c01c03803c12813c0081589280286080183701644640385040546587),
    (128,0x28160a2805050c11c30c07415436820827404c14834c018408168108058a7496807427830411c10403867411c00001834034812427827c54803425032413c22407813415833407804013c14001816c53c0782180647582484501781407780500),
    (128,0x5818025804c36c12436c07031818011805503478002c24c21436415467022c16402c04c170d2411424c04432408827001418811407448818808803415455414063404415404408072835865c44011011c41004002453c52822014c36830c2200),
    (128,0x7412c27406c48871032021413c52c14d21402012c020028458578160458130378074c5801851013c47471c31003020c26032455847053018043000c13c33826020c01c16441c03456010816002816c30805022803c15ca3c0040501643500787),
    (128,0xc17860c01c37037440828414c348a8428400811840801c28412c58408810417430408804c17850001c02051835c23003437422424825c12c45c04082417412404814c97402044803411813401433051805063c14013854003c02037836c6142),
    (128,0x5836c15022431816c01801c650188a5003061434c32c224258154a5806432c13432c02417c34c26c22401412c71406426c14c16c05434434c03086417c13417c0640207340442542101202100801441690440800381201380540643200508842),
    (128,0x6c714120278d5c91408c22c12018c12002c08c18c08c03847434c684810130384b7081001c30c27426014832833026007410c17404433010c03005461c12821c00814816c34800806c52815843811830403c23805036c22864403c14c43c0545),
    (128,0x3455414c45060815400805c11c71c28045c00414840402c54c31c10007012431c05447008033014c25058c53002423ca4c12864c01822413c32404468014828001814031435421803414813402c35414805406042033c13883854013c04002c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_10241 : SmallSpan 0 bad0 10241 1024 :=
  small_rounds_sound (xs := [(128,0x2c364550a6c31434877c65083852422c24505833c71426c22c12412c03431412401406c11031c53846c058154458034284b3051025c46096433083411013c61003402835437c47044c56420c22012453042822000c16410c0401281640280400),
    (128,0x2012c12008438852c08022847011017006828011008000c21c35024846818436038846803875011c20c02875008426c51c10811c02828410808409036836014820401836008822804813814809028813808808c16814416808c0181440180900),
    (128,0x4130a0407c37817040001c17895c284e1c06c11836c07c22055c16443014c35c02423007051821c67c02412c42404836431812041434c11804c080338d7016424823417003401426416056404818451034024807032c2202140401744400800),
    (128,0x3094051423065032045842411418821402401033435021c560388134c74c5018805007838c33426023051016081007c56013416007825813405803c68c12018c07810c12000c07802c94020821c32817472803490814010804856c34007821c2),
    (128,0x5410c25404891c38037885035c10c15c07c87030c01c26046498023020811c18441c00803018013005017010407005001832818c63825052808023073c35821823818018848003801815811806015855805046003c18413c0440905840104242),
    (128,0x8817818805c32057803448c19033012428c06c33001c65c22416412401813436406c218090154d9005c06c13c36c078874f1425442c33418873401034031415c470d6431402022c25433c14021022013c02002c14015854002c0641284640100),
    (128,0x6957428023435033c71022038017418002c71017401003428853059062025011c45003412836453083400c17840c02002453c60826c34431c33824c108178d0804c03817833806c20411c20404014413030004003071c18826c07071c06c48c2),
    (128,0x54108154050a1c10801c07c11457018cc0403017003005841835023c428144724470a2808055011828c74835002c45831813811806825053804826c61434423c26814818d04806803c14413c058158b4402c25801412411404052c12402c06c5)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_11265 : SmallSpan 0 bad0 11265 1024 :=
  small_rounds_sound (xs := [(128,0x2411812401438411808405413438826c454048724780c1424c38813427812038808c47803415c13401403055c02023c24c11024c04822019032003c16c11016c03c070b1008c24804019024007c38c17038c00c19099015420c03039001c27c2),
    (128,0x5032020c27432074046486460c12010c060d68320008274250184d5001c30814030807412814c22807400418430401c23814c10005441c74c04421c15814015801c04414004407842438417423028438408907c674118274030140f883842300),
    (128,0x7812817802448c32801828c16419096408c01815841803074097c22863818c16c78c03807477c11049012c37c01429005058465869821412041402411035826c82402c15c72c09803855811026027c15807c05461018451006014454c4684600),
    (128,0x2031413422c37411407406c13412853406c08434838c62c22013c22001014034c88421004c13c14c02c08413c08408cd1c30c17848824010c04006496d35c91c20813032831840801c170a1c08c31450403029046432827825483014073008c2),
    (128,0x7019427004c30413040404035019410006092c99409824c23811c13804029811c09804c13457424424c02431445824004417414401825817405803874c53013441812413002401805092862046c38013c48008c63431424c42476894847426c2),
    (128,0x8c53815c27c43c33801425845c15015c04061415001402041032412c27c33c12403c05832c14412c06c73094405867c21018c11005829858c02847c13477450c27c05c91c48065800c16020c0201283943082200503601702340081600080887),
    (128,0x8452c15c66438012c08000c11c36c13040c04c16c04c06428c70811c24814010804004801c18411c004014584040a54d8434453022821835045883463018c530028148f38318228084148984058518150318060b5c33822c4205143243286345),
    (128,0x4434028c21447018047006468c14018c03025834002429844411814403012411802403006035c56824855812c45801426818026805433431038041416018016001407878003425429411029409813416c33409802011012005404c31008020c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_12289 : SmallSpan 0 bad0 12289 1024 :=
  small_rounds_sound (xs := [(128,0x2c144a2c03061012031004414818ca4804403853430c26049472022ca8810c12c70c08808832010827012832003847000813410801c32453402825460416820406022811840001c26856814446017036803826008c36c670a1c0381183380303),
    (128,0x4014814008446c54809425c11832823025c09417849404453012813008436452809c23831819c11808859c19c09c08421432055423826c36d01048415417825408404c974c6c23801417811405026c17806c02414836852c2240285344102500),
    (128,0x5831426042c47015447001037c314158224720314098e80458180a5801026c75432028467c12857c01012013c32001006010c26005c464768860e2c19030c18882c01c30c09448454033c19020817873c01c208090148290048a1c10401c05c2),
    (128,0x8130508070a40d1c384234104134a0403408418830001842811c22805813836032065807811c17805c75031c038218358588188a6823818803802436015486815016005006806053022421817031434421802413012404c0441300440387),
    (128,0x1436c17109434856c09026415433821426409014449009421413811409c41033804849415412415409408452401027836c35023c29821013c81002033c15013c09816435000c29806c14416c07810c14400c07807c78c60829c0641884640200),
    (128,0x3412c23403c38814478800c11852c14040c01c32c06023c26c70815467436010806003c14033851840401c16c41c07421452454024823035c38c274140148a4007408c16c38c04802875c21822813012443002801815c11809019035c0448900),
    (128,0x74d5813821448435809823033811823807029814c3980907345181242701841180840700241401240301a01400a0030058b4c13448824414c04401417cb5c63c81402032473068803431021863c48832c32026464051013422852011002000c2),
    (128,0x1019021004432c12032c084e9459010c25023c19003c04420c12020c05015c33430825006c32019444400812000804882833426c21c304160b0402886c13410003c7a053409841c22817812808854457808441c19415829401c0983183a04703)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_13313 : SmallSpan 0 bad0 13313 1024 :=
  small_rounds_sound (xs := [(128,0x4c35416825c46015406004466812826808474017434003844c12814c05c31812801808049477428c45057c19937c05c23497411042438897401425c18c36ca2865c01414071402421036428c23812c39034ce3808c16418c02403c36402c2800),
    (128,0x5011415002c47831404064c14416014404c0617600782a043437462021017813c47801002010c22005838834882c23410c13407c31850c05822c11c38829c22c05815435800809c18819c0a01603040184a001c13c11c07c04033c0602245),
    (128,0x48130500040574188774034194b1c25c23402813c72804c55c11c15c09017d51c06c29003839096426856c11446c084a6418866401822433035864033813c63801814071432421805033021c6402241603240941443301502940585300606400),
    (128,0x883a022c47431416c4140688103a01882947589a00a42742881241880643a41240a407411011c51007403c36075966422c16c22c03446094433c26410c16c10c06403c16c03c09044834425c42010815480802003854414822c7041440040342),
    (128,0x1c30814883c35830807822848433091c20407819837803c21c1a051c05435819c45803c18419828403c01837c36c85423039816482824c39801825416837c23025401812441802803017c13004814c17c04c04806819c16802053c59c0142587),
    (128,0x20518134c1433811803803c6803582444302241783240142307581802301503580a483008014018001407854005026032037814428435017805007034411014406023431007840c220160a200601a473cb3426007c72c28440c0341984340700),
    (128,0x5432020824439c38c42849c10812010809c04092009c24420416410405029c1640000441689342482440a43184282500481341480a822813402801c15c38c12061c0a418c0a40a801c74c55c28013834043468005c11825c0605243583382303),
    (128,0x1812811802444c32806849413015413009407035404c29c59094811422434c14804c0383141645140a867018837002425459ca48c3826812046802412c38823c42401016441003804858812c29c32858800c25c12c138a2c05c00c16430c09c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s0_14337 : SmallSpan 0 bad0 14337 281 :=
  small_rounds_sound (xs := [(128,0xa41a81a402c3201a802004c15850c18024c0a490c03422c28016028000813417033400803056015842c09870401c290098f7021846821c15441c05c65837013046817057009026801833c15829439013c09009c6581282580a4740b483704942),
    (128,0x48f6c12448c47c16c07c02c66c59c274418288158b8804042439c190c1812059c0382180743706242785381a843808c22411422404c4643a432048c17411417408c0799140642784a43a426c24016416046404006c1a416c0101707a40202100),
    (25,0x7c34404823412811c12803404811c0480183)]) (by decide +kernel)
private theorem small0 : SmallSpan 0 bad0 1 14617 :=
  (small_join (small_join (small_join s0_1 (small_join s0_1025 s0_2049)) (small_join (small_join s0_3073 s0_4097) (small_join s0_5121 s0_6145))) (small_join (small_join (small_join s0_7169 s0_8193) (small_join s0_9217 s0_10241)) (small_join (small_join s0_11265 s0_12289) (small_join s0_13313 s0_14337))))
private def bad1 : List Nat := [1, 2, 6, 9, 10, 13, 18, 21, 22, 26, 33, 34, 38, 41, 46, 53, 57, 58, 62, 69, 70, 78, 81, 82, 85, 90, 97, 102, 114, 121, 122, 130, 133, 134, 137, 150, 161, 162, 177, 178, 189, 190, 198, 201, 202, 213, 218, 226, 233, 238, 253, 254, 266, 273, 274, 310, 330, 342, 345, 346, 357, 358, 361, 382, 385, 397, 410, 433, 437, 454, 457, 473, 498, 501, 505, 518, 522, 526, 538, 541, 561, 562, 578, 597, 598, 614, 645, 658, 665, 681, 702, 730, 737, 742, 762, 782, 798, 826, 829, 841, 857, 877, 893, 918, 933, 946, 970, 977, 982, 993, 1018, 1042, 1058, 1082, 1090, 1093, 1113, 1170, 1177, 1201, 1254, 1274, 1318, 1353, 1358, 1402, 1437, 1477, 1489, 1554, 1578, 1593, 1606, 1678, 1682, 1738, 1750, 1761, 1822, 1842, 1857, 1873, 1917, 2102, 2118, 2238, 2277, 2326, 2346, 2410, 2433, 2522, 2578, 2589, 2762, 2773, 2790, 2797, 2914, 2946, 3105, 3193, 3238, 3325, 3482, 3562, 3646, 3690, 3802, 3973, 4090, 4102, 4222, 4257, 4358, 4621, 4722, 5118, 5245, 5278, 5657, 6182, 6433, 7217, 7654, 7778, 9106, 9121, 10642, 10938, 11862, 14422, 15409, 15618]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_0 : Span 1 15618 1 3 1024 := rounds_sound (xs := [(128,64,0xc3593a5147a0145b89423b926965e0a992086d263ee720ea0c459071dc61ce55),
    (128,256,0x21c2e90f3a372e32215090d78201fc73e7310e34803ad0e01f76461f20d45e00d34350d20d13637005561c75700c32500c04134090a60b317c390223220191),
    (128,256,0xf00130126453797973dac5e1ca581075c3735b361ac0049c2819d0763107276113343340110ad36782635b49491043c3730103520101aa08b98b0),
    (128,512,0x2c4f410b045c02ac85d188b7c97b4cc9d3330181a098d6040084ac687f93045ceb895c03c4994a14351c1980926a9e3619e6dac0135163454110e610),
    (128,512,0x5a95af1f271e16624e9ac8a72b6003d0060300d001fe81c504ab09f84f86a6a400b99d408c0ba39203f70bf2159b680594bc8dc1523275e970163),
    (128,512,0x366af18495f1e4ad72b00b53560fff2052a49e3fd644bc772ee94298ed97204f90d193c032fd101d10d8afc60164e7fa0c9930c3221902da3ace60c383),
    (128,1024,0x7a99c373b8c942074c930160c1d090401c71e1972010241c6828185610061d374c08e007058a40fcd2d63bd936b1cf9650416473337dc1a9324cf707081463),
    (128,1024,0x2fce39347620fa1a660f9d8464e803e40f89f66e481344fc4560798bb1fe0e6510689051e00f1a3ac4c02e462d983c060892d2ad594047d440)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_1024 : Span 1 15618 1 2051 1024 := rounds_sound (xs := [(128,1024,0x31309a40b5333181fc3a80649190cdf36f644a61270b247b44d3345e698449007592198e30080e17008015a349e62f43a641f7a001990ae8cc1e),
    (128,1024,0x1a281dc6a298f08a423313c42301f87f91c6bc4c25ee06d092e96af609f12f778467c510c2232b023900884220bac0d077d81121130f0143dd6aa02a46652),
    (128,1024,0x1db9b20c77310c68734461254bde63dda0ba42cb93ae18a32119c692dce243d780ff01b642432d806d3144c8037eebb73c3fe140b69a778e2002363955309),
    (128,1024,0x23b94e71f402812862a574eb73ddc8b24d847331cc17f39f421c63d1c5512f936a31f2c9bce0cb0ff3f4e09cb8094039d15060ddc0703),
    (128,2048,0x81e05b244893f050846dd770028314c6d0cdb9a139269e3fdba80596580c293063c8d6711f26c80b620a22be28e42c1027023a57d47005431ea70d208ff),
    (128,2048,0x41d30bc809c7f96674dc070c7fc79012e6f3710d80e19052cb847f96311a0648803e48293602033c03e03db039346ea46688a92224c16dcd4147a37e4a263ab8285),
    (128,2048,0x37c013a297581598d9064e0f1d41392f6923fe73809b90538568c2f13f7741258114021459f2474c08f1903351664a4015185eb0fe00a81531bf40),
    (128,2048,0xa4a0192eb111f5360191a0c1be8033667a405c3ac24732643c4c8055902b420ae477490c23eb8c15f99ea2be208c7b5e7a2eb1e120033d1049d227785a49c6b)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_2048 : Span 1 15618 1 4099 1024 := rounds_sound (xs := [(128,2048,0xa280e851d000b852a60672bc6b1600129bf0544bdb39aaa04f128ef1ef21f1cac190afa2b62e067d0044602d3af4038c1e219aa61470194ecac9483),
    (128,2048,0xacb4d200b47fcae27e6d8e9381212bf035b07f88e311c00bc0d9caf262e06c1d95a9e1fa3206fc7e9d63005ce30612e05f202726da908d882e4),
    (128,2048,0x9516f0db2b5c036b37320da2ca093b023856c46958ca295f7ca054c0181a346434e31c4789c0c805dac9c0fa19c4c7e062b4e4505820),
    (128,2048,0x1918fc012e60c81b238b5975802d514795f81863ea41695f4344be780eb808c6a0c5ee0010c3062d16c2a71b918062a6f672d856102d060c4c1890311508d4080489bf),
    (128,2048,0x259733f34a4819989a0b9264531df80729e7801c9b2ae38b29e34a535c8b7cdba05149a1bd5f43e3f7591b1dc3),
    (128,2048,0xec62f8f0e8241094012b0da4b034320cb6e01568bf83995269610591f29c754497a321fedac0ff891826d48779c5dab0409dc0268afa4158a863c39ddfe0),
    (128,2048,0x48f8e985c685841ffec40a45034dd4607c0c6148a02bee2497b76651a60d30a29df06257c500ff2ec00d4ff6810b087306b651f33e505e84bc5f8ffadc16905be0109499e650acb1b0767),
    (128,2048,0x32534498639c0b0378cba52d98da4035a78de09395f662038945195fa720e3721e4a1994c067a808800e030f2eca0eeee9b48)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_3072 : Span 1 15618 1 6147 1024 := rounds_sound (xs := [(128,4096,0x46802a4032ccd398f34d8b00666e1a010789fba8017bb0bc183eb1a89913716a0ff12d720ec20216e5052934ef6201333d6262007c62cf307c131617960115003715e67),
    (128,2048,0x40a06480561bb255dd39240ad98f94864ccb7d381ee60adb41c4bc002d853d0598342df5ac16f04e737e0df0bdce990),
    (128,4096,0x27699ee38bb9adf91f0f13199003a312402bc44b7008262fbb7e153c7544405592bf17401586fdd2c7f877b0b030e9622a98f691e68c26826c4941c368c93c00af320795f),
    (128,4096,0x174b8d91ad9a2b7490b82a0805948ef3c15009fb01b95f332312727e3b8627cd1c60f7207c447d3f8d8401bce459955d097abe8ba7745c0ff03a6),
    (128,4096,0x303f32f9ae78188548cc87ce09700b78ff03c097d0414984f00f89086632d303b996dc51525e1b0616463d30c4a187f9be024fda8590f),
    (128,4096,0x2f042968bd048b798f81a193f20e23eddc6bc8a6478246b9c6b800f4c4cc00f49cd0216561e9882e53d826a021d01440caaa92a07fcb2086e22d515f0888199620817ff00fb338b0),
    (128,4096,0x170da11405f84694c93cd36b1d2d44e5d8040abc0a3148c82440161809c8c2ec022d0d770794cbf984019b6800f65b107fd4704b09bf0df74c393213),
    (128,4096,0xa943fc4fc566d514666c00c1c5032c4190394e4f529d406f02764e4dc02f81fd0d7249798b184598f1543104c4a3019334429abd0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_4096 : Span 1 15618 1 8195 1024 := rounds_sound (xs := [(128,4096,0x2a29c51246285ac80304af82038d892f09096330208440c304045b4015a25e3ece11f8f2211ae70b46e09830d835d211e703a7bdc500664cf8c2b22a25f4370),
    (128,4096,0x2c619eb00c81087945705a50108db4b19680444d1081926cc17802099ecb02084c281ebca9908758b9d92f8ad7b9401fcc4c90538139de),
    (128,4096,0x32c622463e3440d801210d994095a4d9c570853a8831c0e58c9c51cb4e8db86a35ae4af94c15f54594b474dc02b0665c374e0a7f016333223040e38f9),
    (128,4096,0x381829f9d52a84b9b18a173052a033f03d113f1d80151a15155f9087d7328d5742beddf218e7bc66244509787892fbf603e892ba376b0489334311c0c1c03),
    (128,4096,0xe8c8d10cbf8c8a60ed44a1883dd0264e9f4160cdd0b0110c5580334d8401aeccf360554e7e809d08dce4a79ccf5d4080fdcafc29c4389cf47b004388de98fc94512),
    (128,4096,0xbf02be47fb58004db02299e0b02283138249d8ad68ad64688ff7572be85a91d863d51c8f84d08224d3c2bd2862c027315f403076f7af99),
    (128,4096,0x36480f6be1a802300d599f8d40358b58023f323c9446c98a5ea3fe9e2eec0250dced4470090558a11acbcef2c5fb54a0df2242cac06f8afb9c860d1bf0fb30456),
    (128,4096,0x7f46300613ec602d8210cb082ff29f52e3cb0d417266fc81501147f8234aa795f37621f5083fcda8afcf30303b98b20233dab038df14c95f)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_5120 : Span 1 15618 1 10243 1024 := rounds_sound (xs := [(128,4096,0x838579910b6c412479190db0a618b16142cda6ad259d2fc392413788fa1801a3358a685036758251086b12f127898008929283924036e200d690473),
    (128,4096,0xc4f89581febe4059e4bd7e1f2c651a71ea24ec9d1509f82313f4d001bb310537e53c57c8e0441986ea764f8eb81e2803647fa191824199416f0480b2104cf7),
    (128,4096,0x290afc6382ba13f1f030a563be24e107fcbb47aa550ca133bbd3bb05b73328bd4d0274384141ed39c6087238025e2e0b4a01083),
    (128,4096,0x31d564bc1d418c98ea88a2e853d02e5a77705c7899984f8ae01037a48251b9680ba005311754e09b93d6b4d01c40ff958087195201),
    (128,4096,0x1e5354d59136ec81a9f060b1ff6453cd729a27550785a01c52b2e665c68b983f3221f9738026c3a400c38009243de889f8bbca1715f1353b0b0),
    (128,4096,0x26312a8ff217717e517e092d6fb8511362cfcca661ffc1cf66310d4f00a921e579d47066686fc1287fb62aaf0a99),
    (128,4096,0x1dd988b15fa9f913e25e7405fdb7c1604d8adafb82180ce1508c6536275f807b5d24d0b14413257c4afc015826429b4ab01bf88d0e71019d35c763e20931317f3),
    (128,8192,0x1586c48729e6f6040ed21b9e16a0424160b817e87f8edcc9ce3fc41660ae64179df5c0014941bdac1f2347f1b4600dfa49bb12ed10fbc06a80271107462ff0c27fc21e0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_6144 : Span 1 15618 1 12291 1024 := rounds_sound (xs := [(128,4096,0x5d24bc46d0f9b90ff981c35531f927eea87be6ef413a4515dbdcb787598f838749908c70edd4d4503fc0ed7073917cb382c0265873c504e30eb00af1e420),
    (128,8192,0x155285265e44889b325eb23a7409ee50b2027b0b75d6660847027ac813cc31a00ee302781ea803567001078f91f73981c34176c6a6c69e837c60812f1e815f),
    (128,8192,0xb461b3c86c980a0cb5801250969045a800f190281864801e2646533e18189b01672121b45cd0868c7d6a45731431346f98d2112b0412e15264bcc0e0b0),
    (128,8192,0x1ee0023a00cb803d0c9806c3427ed2f0104528c5890e306f0848087b448c6853f30da5a32650443fcb583fcab257d3400fd600a6cc470d2a507067),
    (128,8192,0x2152bf05a24f0943013cafbe0c97924cdf9af65d944bc6ccc1b9914a316acd37e0151a805815a3511224c6048f025d87f83d07fb73002a063221),
    (128,8192,0xd95a0b9909516f05cb27dcdc2a657a051b1c10011482c430029390f58860083524ee08be4d796839a52ff522600170c19c505c081480fea0676d31a14f),
    (128,8192,0x5c22f587393900ca06958021e807f08f885c825af312029aa814cd832928b509661711853e64d290296100caf9f24ced2127705bbcbcdc03f22a810),
    (128,8192,0xe447f8be245f0030a30d30015019c83fc9204bceaf241d25ea852be829605baaf323334546228058ec0ad4814e462c24181)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_1_7168 : Span 1 15618 1 14339 640 := rounds_sound (xs := [(128,8192,0x84008f90963cc2bf8b6a01031a875817a57dbb600be605f0c4a5d586073a332281f41870a4fe7dc09b23510baa42484857d4ed223825eef600e4189a089f9a3a10),
    (128,8192,0x65622b532663ccb81f941182002ac909244e06fcb5a47dafc742f04759aa5b065180541ff0605792806b30c27229c36c6a41e080aa805530d58304402c020550),
    (128,8192,0x52d02082516657ca221470068331af4c798b962280a42402b1840c1d5a0861309bc942cceaf0c8b50e830e4cc56c57cbb447dc0c094fd1d039f),
    (128,8192,0x74365754c52400ae691f00831815c0977216833ce4075a50e402e923f40e041d0ff0da3a2fc97600dfc2be91064c11936cb79c60afbd05848f80c261ab9963105782d88077c0ff),
    (128,8192,0x6e4c6c85375786a84a5c146d2d2a95ab1ef5034b9e655064bccfc13a801ca1b6c4018864809156b8ca34b32c68bc161185a4510043c20)]) (by decide +kernel)
private theorem h1_1 : ∀ r ∈ [1], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 1 3 7808 from (span_join (span_join (span_join r1_1_0 r1_1_1024) (span_join r1_1_2048 r1_1_3072)) (span_join (span_join r1_1_4096 r1_1_5120) (span_join r1_1_6144 r1_1_7168)))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_2_0 : Span 1 15618 2 3 1024 := rounds_sound (xs := [(128,128,0x222ec8f00b2143b4a08121620446e0ea1c60a86e8110be0283200d196a648d88fac13042017324254068561a43),
    (128,256,0xb627647647e38a08e0b64a206037e69c3b827022002c6c00960ac02213a95e1a01ac26a20207c16257a28c14a21013211c42057a44a25e76620c02c1200660),
    (128,512,0x2100a873a2372258ccc06e10c10b05bc48c0a103180442e802803e0a3c21e33c31201ac70e0203be020821405c08688484dc807186858849a115013883d0dc0),
    (128,512,0x874c01b108543230a58038a821b013c90e00682332ce00a872814211904c407420b48700f823029c067112844a10903205dc52e02401a88f820a1),
    (128,1024,0x20027daa3823b8924439917a505922a283850a11201c238c0214240097216c8c4e23014ce1270e0a0720d403138076431888c142853826c98c6043015e4),
    (128,1024,0x842078c82028828475385181b4827a14380de06494ec12e091e30f0e5624081dc260857e46284ac04f083c02d911a204808c640824c05a0dbe36c84242),
    (128,1024,0x970c7c16e07180bf040c0519c6a1660298257973229704c009410f00060ae201b85ac0c6a1fc03d040c0b3a8501090d8401018063a9060600b06ae10a8af05),
    (128,1024,0xb45180ece06b01b419f815200a23ce24008ae3a200b640a95100888ea65a68d3802501fa8a50e2087c042a0b8888c10e074605606be9)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_2_1024 : Span 1 15618 2 2051 1024 := rounds_sound (xs := [(128,1024,0x14e06a818721081571778752152c0fb07bc1630d4421000749540abc8c10f243e31ae80341b0c0801ab44d0685c6fc1a5c03f1a583fd5a19105d61),
    (128,2048,0x9a29c40f70031034e873c655884501669080682814f20a4163c50198b3036c36c46c10a4a21088430cfb0c3c193c19042ea815b1aae14dc9190c5d1b7c4),
    (128,2048,0x171001441042888c5c442e10fc638881219b430ec017023500cc3868313047f1cea989c4be811009b21a140a904ce14a4027c008893d327a25dcb06027b20f20),
    (128,2048,0xbd040a1b8877000fc1a6630c497190b949dc1b640d002cd44f8076455a8ca1034220586b08cfe028012a48b61123708635bce2b88c4223c2),
    (128,2048,0xf000b8193c00685b8085804f05398eba0d3a52c871c055108129a3433088a9005c220834d01701af8172c0529ab80580a4888b822d8086c2),
    (128,2048,0x12e05fccbc0ac1032c0d248f3030e08dc3220ea5814e04e813a84850a9b0bb0161023c0272242a1bd4ced98f808de06b520d100d41b8051415481d33988a),
    (128,2048,0x67093e09b092a162915ec3ae8cdd87330236179481a86080dbe035803188e000f4150c50285600dfe310c70b02ea1118148cae00d3b1ada1),
    (128,2048,0xb24572179c178840a8797912c03789d74a2f900d0bd41eccfbf011807a05f2c8e207820b722770be20b9e04ac15f40a2016b3162259c1d40100139c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_2_2048 : Span 1 15618 2 4099 1024 := rounds_sound (xs := [(128,2048,0x552974266caaf073c1b2e1f049b501490772198c166004b1ede2980242849e0c76ac7c0e602ed4bb856d44de84a31e94758818b05b84cce0),
    (128,4096,0x8c207fc35b016e425b0115a1508078e76a8217e06221208b21e43dc00a855280846022a166607d01144388201a65794060ad64417fe232420f03),
    (128,4096,0x11184df28f30012858d1c4705a0087b2020700b924965198012551451293e11f14e1102030a722c148c317a00de55ec113804ac13b016ee17ce2),
    (128,4096,0x99244cc05520214484c612051b2179c48c2401a36a2016860a614e2490a14a6310e07244672358402ea674207b002382324203a557216b051c636b2132c9640001435702),
    (128,4096,0x80e00ca0192911814cc05ca00ae2a2c3a10685618e8036a27ce58da88346230068070cc34942190510207d802924),
    (128,4096,0x8423aaa032e1a04317c0ab828762a30284606ae54b638045a4e0562ea3828b420ee579a3280075604ee21303350218a33422922a7d017b81a0c08c209461),
    (128,4096,0x45a684c636c31e200543482113826be17cc18fe062e415a179c048601c834323a4e01446286103a009c33e430804096018404a035921372082228bc18a00a62515e466416e044420),
    (128,4096,0x8c15c221d829cc01aa216e662a082667b206d619de3584430a02441a300606296890a206e68280069e246e39b01900644c19580)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_2_3072 : Span 1 15618 2 6147 1024 := rounds_sound (xs := [(128,4096,0x8c4381a1b8822d034ba310220a4119a104e01f837c804c01b4e14b6364292e20062073801d421d0320c1b00312634ec02b835fc042e40f24678692e10ae2be20a541),
    (128,4096,0x73c07b005601acc21581b100438362c9532588e39d8855204ba3866a6380bbe3c80032c077876e20c1e92ae30e65),
    (128,4096,0x91c244c1bb23cb810f2028226c6829436aa11f6a10a1bce4b001cbe025a566a4c0c3418a83e37a80288024c01c4270044c60aba158e03980cc4219c47d660223),
    (128,4096,0x434100e312400ca05721bd4015c92de314c0a8c31ba04c013aa02d8204228d2263806d85bcc181e50c02cbc137252d201821780645a6),
    (128,4096,0x9ec38f02214002a281e710e9750049029f03b5c44ac240802aa0de0082421f01a1e1ad6198c1b0081646d841b34044c159c3),
    (128,4096,0xaf43dda2a0000700cacd928114e199a420271dc11c00a742c140b226be807820842127c2d200b9e1a2c31e415480e7e3b66499a2e741bde24940e4639f21e4208000),
    (128,4096,0xb8e989e186639bc2eb631821e1c5be206e61446253a038a258c0e5e5d32047e18acb7322e3c17b660ac09c03c6a0762318a1dac164a02e640120),
    (128,4096,0x3020f08af04181029e04cb23314e4003a563c9a1ec432ae10ec26f83f7437ec2de4379e070e2434156830c4737010cc66ee1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_2_4096 : Span 1 15618 2 8195 1024 := rounds_sound (xs := [(128,4096,0x3ac1d42710e0f0e65da07e812a26a5636fe16e800141a7225ee22ea26281a9449f214e81f02440660cc8cda81b23e061ddc005a0cea64be3bd21),
    (128,8192,0x1a08471830ab11f6481a2800ff009f270dc09fe01b84b04c531919d401aac63da23541a25a9f984b62725d230f007692fe2170e019a951b0c14e1),
    (128,8192,0x6ac253311fb84494c3f636c329d5052404d42781c01e489dcc617611c82bff019c485be83c10307054fc6e42572109d20532523e2632809738c8f4481e4),
    (128,8192,0x48e617e08518db214a9c3844042a0c09d2b5012c910cb896ac0bc0c1e10314147c8403022fe233f197186a3000a60192082d844d431f33c048d73c2ad81),
    (128,8192,0x4081bdaa1ba484e0077f38f3886a80120536f142180b088a0201e508768c790109820fc18f6a1b78720c32f0144f092cc6df40346134a00d8c45dc353c00df8d79410121),
    (128,8192,0x548c08e0c7a862c81062308508d80d5ac28c201f0503c01048303017c843a60c888b094146b00ad08350633a13f4097a84f640e6a0),
    (128,8192,0x8cc455e31b1093b01d082f987457027204a500a1ca5661011811b025fc02fb1abe8022860c00889092c80b24f19c287033c59627c2fcc201108aa91270a7b83),
    (128,8192,0x11ae745648f711f4c217626b6182881fb4917829ce21b18cee10a901322132f81cb4494a09680c4f84da040c434be14c08a1888a4a3)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_2_5120 : Span 1 15618 2 10243 401 := rounds_sound (xs := [(128,8192,0x96e744510eb05bf4038a27e11074b519cc9c609451926808ed5358044b216a1056c4352010404c588eb8c22e52c602da949e46898190b03c2101b0cec24),
    (128,8192,0x813147680220871a217015049e3706b1e372e080e062f0a79c08e904f88095825ee06101d028dbdc248472650c768d3b4145e3100205d00f2071ccd),
    (128,8192,0x308267b2ce281c940a0610eb0abd0cdf0278034210ceb04b7c0924028b05090451000ae34f202d214e116cf02111188f127708e163),
    (17,8192,0x11a81)]) (by decide +kernel)
private theorem h1_2 : ∀ r ∈ [2], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 2 3 5521 from (span_join (span_join r1_2_0 (span_join r1_2_1024 r1_2_2048)) (span_join r1_2_3072 (span_join r1_2_4096 r1_2_5120)))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_6_0 : Span 1 15618 6 3 1024 := rounds_sound (xs := [(128,256,0xb52b92830370c732f01d05b2370a721339505b01f04f03b02321d21131704f04303721131922b31704f33b00702901f00520701d32b30760521700d3),
    (128,512,0x30eb2d24285e4292597289906481609538d81b401a4d35b9802c07aab92ab840c13641734480dc95211b059abf4d6a63b02c822c84ac1137590a41a20ad2159acc1be4893),
    (128,1024,0x6d00d5a4527b41c1016c24d22448bb33a41d901acc0103dcd0322cd46735cc0ef34dc1d591c4c8f37f54a904fc01d04e40fb50ec10322d4017016c14b034410d526c8830),
    (128,1024,0xaf41fd087435f3c04065588480d39eca5931ccad1079e20927c4007615412532cc2a161fc0c7307c04961c4dcf33141b7031590930148bb306497b81dc2590),
    (128,1024,0x1bb2c7cffd04f4067374d47704fc0d338ec02324ccd7b038c14f2844b0d06c674d2904d2d6cdcc3d602c01354dc2873afcc4f332c199068d405022c8f10),
    (128,2048,0x274147927d23a6707c80b819101de65cc25b9499329601c54ae91e107be01c55868059b69e03a4851826b033201640c3904308da05a4c0fda7d83270a6487784152),
    (128,2048,0xfa149d40f844b5566100497785e304226554a0a9107012a06dc1a69371081e51cc26192f53aca054406eab4701a212ec0da80d3324a6a9401784eb09fa6f2cc7184f75),
    (128,2048,0x8d4060906534d604b41c1966535c6184c9b8848b920645cc0ea80b539bec3c5a4b9625001ab7b597dde37cb9e01dc0b7b5bf5086b12c2159a3f2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_6_1024 : Span 1 15618 6 2051 1024 := rounds_sound (xs := [(128,2048,0x743016a4cf4e13834d36b213dc01783b9344202e48db81ab8856721c0cb911b071ed65545d9c4f6caaa7dd60ac5e9016602bc348b1a302061b4e36bca935),
    (128,2048,0x6410b1312641b698730bd2c3441f49055316614d4d37ae712416187494093c52322b93c943b05b0026b73c1869b7f5b02749c18b80d105426a04d8683910),
    (128,4096,0x1f3014b56e9521b03dd5329017307af614b9299247f03d765b705333409363b2553075d229923fd0799c1a505e302c5030105fb00bb380933790695209d06436811219d0),
    (128,4096,0x10f5377267d02bf262300d106f124bd271f0793007f026f20b330955707240123c538892959399120c724f7323b0425018d34b703a9679d042503593),
    (128,4096,0xad533d303b05ad31a304b7535902ed020f069122c53373267155170293317f04ff038f03295347031d5311282f24c928a100a306c5693b629b80890),
    (128,4096,0x20f363b23730241824524638b09288739af51df0b5f096523b3607f0487039507f901b796c70a8d35d5014b09a7011530ad6575097d51e10571582fc1af07c986830),
    (128,4096,0xb27245b3bb127eb6b6956b5345d0c7707ed06fb60bb353b018b370703d92be33a87231300a18635050f24375c310a4f0103074f0a970919206501376),
    (128,4096,0xb3b2d4b202fb77f310d5da9331700bb35bd054d080351f923ad01b704c1088d2b7d0bb90a87232f552982c9e05900e500b9244b99f1255387913bd552db0b2d0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_6_2048 : Span 1 15618 6 4099 1024 := rounds_sound (xs := [(128,4096,0x931538f088926e930312785042d3937089f26ef015d0287301f0e45cb2d01e70107398907a30391078d86650cc12cdd3aa5203d554d05ed6a5b018d8),
    (128,4096,0x33bba815e9b0e93566531c70685052f31a5067d0a098a8b081527a95d4567d363170e6906a7542d3557875d2d1906850b9b024d58c331376a156),
    (128,4096,0x95b247b3ee3017b2ee101f102e307b506e333a30299265f5d43226302efbc3705db5535060507ed05f92cf751b5324b049d2107379f57b53),
    (128,8192,0x21be0b2101adc026c913609b900249313edf16a45d86569385e187a079d0245804dcdd8a054533bfcc24407fa089321b9b0ca5427ec52931c491c7c8d2e05cb522581ba414a246bb0),
    (128,8192,0x1ad244e1000e80f14ca22040d3071983441b3e69190371916f41fde108d6081819acdf3ace2166c28052c2236064d684c94f),
    (128,8192,0x46f49c8e4d27037bc3fdcd93a60b50894820448eae0323021f9b1dc114a0ca7288281f04cce2a1f923568010c0ffe65270656913b560c648b330718023cd34e481d6),
    (128,8192,0x59841cc215670af53f6a9d9c95be03198392c9bbc12fac32f50e69b43540760cb52254b1eec0d6a0b53006284bf5632a02b1027e992ed43b209b525998113c9886107b6221aab3d861a05fb5),
    (128,8192,0x244a447337689b08ca59608e9027cb2ca41ad2a08f34b58106d4b564ecf0983907b702360b7b86718099605ea61b7088db4b7c1bbe44e15)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_6_3072 : Span 1 15618 6 6147 115 := rounds_sound (xs := [(115,8192,0xd12134b4f7cc2de62f90a509033493fa47c826c9a704e585404cd8a47cd32c094c242866117d3a5583d7c9f76698f376d987ce4c1a4dbb221f9ceeda97e096d0)]) (by decide +kernel)
private theorem h1_6 : ∀ r ∈ [6], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 6 3 3187 from (span_join (span_join r1_6_0 r1_6_1024) (span_join r1_6_2048 r1_6_3072))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_9 : ∀ m ∈ [9], Handles 1 15618 m :=
  rows_sound (rows := [(9,3,[(61,128,0x1607ca30991625c20e80c251248e25119100604a94910d3)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_10_0 : Span 1 15618 10 3 1024 := rounds_sound (xs := [(128,256,0x3025a49ca581dc1144be10816025a0dc11411e17206c79055c15a06c20a42615a12a15815a14823c41e05426412a15495a10a12a13214613c10c12a10a4081261),
    (128,512,0x2404d472a109099816271221690a03684f302a8478a3602d0ee04c04f015023d80c0a6e10f0041c3c3080b42288508c722271cb127485429b24698a84e241f3b481740aa1),
    (128,1024,0x2fa15a85680c59048d3c299e49f11e08228472003041e172852a72884be1480a16a17067e1841d8475984f606488e4398861c0198c8c40611681089d4011010ae47f04ba0),
    (128,2048,0x3d96a911720adc852423504a82438156028b894703a240fc86411b32bb614146da1d68516271b82a5199201e814506e1040638ba00b42c60430609600f00d5086312a8d),
    (128,2048,0x3f1e3a00701a742a0867629ce103c01e05591d3a1140344008b3ba805642a11c6a0ae418a82d28634197ab1b82b10a5e0878336c27f90b4215e179c8f704c0505cd),
    (128,2048,0x91811a359c240042580e106ee1cb039dc2408afd041218f4a4e30380c8614fc30b19f200261390496048d307071143159a0708d67018ecf1c181486145c54d087d402),
    (128,2048,0x9608ca069c231241444a48527202611f85b0856b203c066c76c87670afa79c427f84694a2070103219e520d864c04e150a76683625b8ecc09960b2a0a14340075a49ae4),
    (128,2048,0x499d4a314eab4c07f93cf0ec0701c8511e5852b016183638ed00c1454743289288026ac05092f04150f301c20e6b853f0d6a72a04cc095221521)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_10_1024 : Span 1 15618 10 2051 1024 := rounds_sound (xs := [(128,4096,0x5f0414a379c759e14da136e718c097e1546159640b2d7aa192446fe153472b218a60798c8ca07f8022e17443534254e176015be159c76c6a17ca726321c04f614861),
    (128,4096,0x56ea7204604169c105a4408768a462ca2883a2819cc16fc18bc407e493617c81a802858096c1168057026481960173aa784402a70bc150a1078104c428215e8712c4),
    (128,4096,0x33f13b60c8654b911f43816c023242a00178011a44240227e11c21b3a271076cc337673ae11e0126212e2802a104e383486ea42f453de00ae2258148618fc134a16e403161),
    (128,4096,0xb7c55588294179414121c8a0d161792212c640273b6183403c035a215a00aaa62c4c61209aa44d4286a01f232b21c301154120a34500248a5ac3af87),
    (128,4096,0x61a7d4012ea7612069c1c5a10542c7414d4046040ae2b7c51b841a41cbc185c110840602126701ebcc693240146773e24f6a10828d0a384176413a80),
    (128,4096,0x13008f13c56288a16a539e010fc0815e8186e10dc1db6054e167216ae473a1b04d642369c1500deca4e601d5e706419cc127612c42a38a79e6840215e13e402042c8a1),
    (128,8192,0x4b0d5a0185708b1d607240ab097d11d4d454027eca84468116095e354cb213d53c038c394251cd3d421e98582489cc770308e49056420964546000a854e0e5a01),
    (128,8192,0x11708a0881c4e522231b19b90011829cc18ab0b949d1a0f022125818d50a125a750c332236384c30a378239d08499e12430bc26f9002285374a7bc463c08cb909242a3e2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_10_2048 : Span 1 15618 10 4099 420 := rounds_sound (xs := [(128,8192,0xcfc29a612d00a5f8443c321e17f53a7d96064e16a175e39d2897b8832aa069200a9df282e82418120e790f4c276204cb00e1057b80108c23c517506148713c1),
    (128,8192,0x12b615dc0a3281a7c205a14b0080984d38231812672121847b146cc312d38c901d29054a71d1186b8430c216a1051127d953bc873e21a14b36220942bb84),
    (128,8192,0x3de02da8c1e4216847383c650dbf830681203252a84dd481c202d3038d854a06c0812bb14e505524e4e034e0007c9cb2c845c71db08a988aa03202a),
    (36,8192,0x884168708ed91adc4546a59b242c0d425aac25)]) (by decide +kernel)
private theorem h1_10 : ∀ r ∈ [10], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 10 3 2468 from (span_join r1_10_0 (span_join r1_10_1024 r1_10_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_13_0 : Span 1 15618 13 3 1024 := rounds_sound (xs := [(128,512,0x112a82182031319043c21f6d6356208a038219048ba5c040cc30669b00c080a921f806d88a05034289640980836169a000320150201028c4401612818ac02082701d304c8340280),
    (128,512,0x7500ecd9350820e86cb24f1ff9640587541ec07b6174af83c4d780682f480d4d0301c02096de2a001d3348c8210c0dbe0643484bd8611201b1c4cece12435d013c26a69c0250ff),
    (128,1024,0x790af41a80bf943e3550e003664816143c2cc08bcafb11cc819091c19f218c2e9ab2d6c90b68e5c370822f011964a02c91490370a35a97d0ad070d11c092cc5b079e0150),
    (128,2048,0x1fc0926cec000083f709cc7219a4881fc619cc3080719a13049a0b58198b47e30264c58d8812f1ec0d6c1070bb847da082005491930516c11941c035c36b404100e049c70),
    (128,2048,0x3a664803e07f8ee07d001d87f8d86a34210419a046603840d61aa6021731b84fc404eb24a07886b8c1bc029e5064034f98f9076b2780b78d4f80e3693404c4cc518313),
    (128,2048,0x404f39f5e61ee986008f017220684534246eea0160eb2d1d669b3d3aaa0cdc0746d11c91209d8cbc00a0355466381c8a60a032b8490c0334c7039c727d64e80f43),
    (128,4096,0x446011c23354144800b228283758b3980dc01484a9d00d6017c11f720758158037c0ff3ee902204a001b735470124139c074e26ee3025116306ee82fc356b471512d662d9005b003d4),
    (128,4096,0x5a93757d10327c603c3625c328295db05f5052022cc6177033d36e30514089b67c5078b93e4025e00619437056e051e34d036e806ea383ed20e938f62c20)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_13_1024 : Span 1 15618 13 2051 1024 := rounds_sound (xs := [(128,4096,0x2b2004f03ad94bd09a105ec0b2f1013334024d227bc05cb03483a75273c23c434de04aa0532aa74057d04b470e907de053e448738ad025917db4119029f08c223100),
    (128,4096,0x244033a5ba00511c96f37b7296d0196137407a20247685c703a649d0b8f0b32925691903316373a01870a2a38e4018a0853427009fa3b7365b00a48109b08b138af0),
    (128,4096,0x70c341108830049a650038d0c855cb60484003f02b0492162aa11969631232c37a4620707510589d86b38380091c7ad3c1056710686332a09a4018e6341056e0199834cd),
    (128,4096,0x50a1f7782b103d11dde04da9975b0c38ff4ed0a963dcc1a350ae492f30aa500bc671e3c131bbb0dfd94f10dc92782651c075d0acf69db67d001c605d72),
    (128,4096,0x20601032aae7f190d0c52b00b1ccc6d4cdc1cda02d03663302b0a8f0df605d5018762763de736dc0bb902ce16e844965bb9092e33580de90cb893a96),
    (128,8192,0x426799828be5452c5b802ce30b8019be4cd4036681938e2d603eea141b0c6f13e8053b27bf30c5c15f20bfa004d0410005cd82352045ebfdccfaf2a7e080912140420ac26b8),
    (128,8192,0x2ca083adc1cc0aa6cc2f01f8843605c040b2651e30275cccce079623ef19709e00a5c0e9c0ec8c665821940c5c252cd12c1aa1c149aca29664c83670067260450),
    (128,8192,0x19a01c20e63c673502fa83a6e040c021734bf8011d9e7802cd36d7b2a780970051632681ce058776658d02ea6191a5bf60dd163ec32db811aa019f08dc91121a526610e3)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_13_2048 : Span 1 15618 13 4099 117 := rounds_sound (xs := [(117,8192,0x1284cdfa1451084a184d824fc6a4c6801b9ef02270ca2a695489e6d922871ca071d8a848260c06f11239835d404702c98039b00cea536a6cd39)]) (by decide +kernel)
private theorem h1_13 : ∀ r ∈ [13], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 13 3 2165 from (span_join r1_13_0 (span_join r1_13_1024 r1_13_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_18 : ∀ m ∈ [18], Handles 1 15618 m :=
  rows_sound (rows := [(18,3,[(43,128,0x580401806f3629a0c78520bc46c2e09901c0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_21_0 : Span 1 15618 21 3 1024 := rounds_sound (xs := [(128,256,0x4b1ae14b4cc1d81594da12c4412ef1451bc5172698d217d1a751247519f4364aa2681451cb13f21d13646314d51726317e12051413c21510e25983520b41d12051511411e2),
    (128,1024,0x51426c08dc23e8b4623b91c223c08d24b58a5e427092650fa8d030b207cad189183170a0450f93528430bc6261904829892aa2f40c2424521de2e38924215094221e103a28391f4d508c1),
    (128,2048,0x99c846091617268ba120d0b7a14308d7c82d0986103a80d8482906f11842948457094f118a23ee017c01d119649450178934d43627dc4a48b78250a215085e8901122c2d584a691c88),
    (128,2048,0xbd485b740914c825d443bc5620a971364314e8298a1216ca8d1c4a78d37133047051c829b210f14884441a4ad52c845191aa521581422f0c9dd101d1508252866e89fe1),
    (128,2048,0xbe51e843e8c3859ba21e05e70a6f12fe3ae463b9240be2c230a356898614b637d043c11f22c26e4b7c88d814ae840886894f8a8f35680407444a2438244094b8bfb2),
    (128,4096,0x37e189650bc282520f61177221c10c9117328c01752153d452d206313d410bc118526aa83f817df17f74695157616db153716cf220c202313f5143b12fd235715cd12ff54191),
    (128,4096,0x1e27d11617135f25c723b0129a4791a54943bdb0cc12ba81e9126f1815446e163e278c53cc128a1396405d2285404ea1f81350481f16f9124024fad16d816b11ec5357125e29a42),
    (128,4096,0x603200e2ab529f359ddd911215c816e20cb12e519e6584916a724aa41fa568649a750ae191540a725641801466c12ac155e424e4008142c21eb11fe14d42)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_21_1024 : Span 1 15618 21 2051 679 := rounds_sound (xs := [(128,4096,0x16423d21297188818282b49131519e61155135f204ea8011a9517b01de65b228b5442c4102f1905121841c114c44bf724e0253117bb1783147a494b1c422b0721a64),
    (128,4096,0x4ca8f27149217d7182a2b7619ab202042bd16ef43f5876110e713e7458512971b6712fd27bb1bc3106221a314821984224929d15cbc10f610622cb618e1b50c24252),
    (128,8192,0x9c242821bf0929e07e4a2c7416c08b10513aa536431b096e2076022785847a9f588e2c257e10df938310c2221a9430b8adc10ea4821b17f2085ac57b243931256411104cc687612),
    (128,8192,0x1ae2862d23484453c8b522fb341751007885582b18436291a405ccc430e130b88f7494462db251a890de063ee2e93175a222995bb847892081141885e070eb51),
    (128,8192,0x3002b4513d38805c85042dca2824d0f0108ca2ad3211b0c3b8433b1275221dc01a04b6a247412ae8c27857c8335c52788827c404e4093811509220548c2308d),
    (39,8192,0x7e04ec419d5091e91f7222782203945e48c1e45812)]) (by decide +kernel)
private theorem h1_21 : ∀ r ∈ [21], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 21 3 1703 from (span_join r1_21_0 r1_21_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_22_0 : Span 1 15618 22 3 1024 := rounds_sound (xs := [(128,512,0xba16710db9a66462cf79a94745260813709a7512fa4714f98cc5328eb15b805456f46f137905444a89302de94440a21944d8824c2a451622b8cc452e1512ba054466c45219889c43601d1),
    (128,1024,0x1062238e4e154c30758793163428a8e4b2d49e6668a7ae6de20a68c8b0e238a1030abd07250f817a6c180de4e9b87267cdf42f5c6f166d9b921a4509433e941859409b4716833131f55d7),
    (128,2048,0x612056cb7c5b144a2b044919a9d762222844beb10f17e622d5e0f8833154681bc491b8c546ee8456a0299a126922d2d02e82d74036e5f44b2d09942ef2acf438a28b303a22844eb9a2d4),
    (128,2048,0x10f6990d91ddbb24ff24b9e744468c240f3bdf5122e2c247f8a774fe284443593f91231acab6bd4f147e95544508a79037e93ec6b091b915e6224c25cb48914caf2ce9e1d4053),
    (128,2048,0x493180a774cf10b1d1806623b41838c1117823b3c222a1237c7e39ecceb93b9a2465fc288a4f21474cb492d841139fb3c00ae9ff1b2e392c4abb8e1acbb1a7e40ab5190),
    (128,4096,0x19e8a05b106a416b875893089ea9340892db88b8b71a40c80be88e8b1f3982b93f723219116db1573035b13eb77e98795c35d6831018516cf719b62fd147d10f9c1a3d26d121f0),
    (128,4096,0xca52cc1948880a12b8adda13aba9ec11b8486d49c89db8912b1a5c99f8ced8137a0379160e8378b5b9529a2ac88af9125a27de8b89cf08879a3b8803899f97b49e3165d1329186d9),
    (128,4096,0x1b91191150da64b350d76c9404943874c0faa0b226579cf292d123772c51a6d1aa3a2df3213647d1903209300bd78cb100516b54061a1dd04ef01c9a17d1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_22_1024 : Span 1 15618 22 2051 640 := rounds_sound (xs := [(128,4096,0x71e8af292128ba391fddd174f1a1f129d353d2ab7a1dd0c1b6cbd19b11e3d6bf31c7377eb49a51d6f15c7710b235b1489142f12e519a53a0537ff410311233185186f7),
    (128,4096,0x44b859ae52622be47f4d4674689dc7a5cf9d46c0dd0d5165c7714d0fde92cffb518a89ef399969b9b88bfb8fb4b3258ec8a76c8da089368bd68ac7d5e088bbb36399f0831),
    (128,8192,0xc1500d9d48250f7a307d38c5bc0be9033510d027da257c4b2a20273315b98fc4dba8e2b40e8b186c9b2a915d106ac8a448a0263774496b97f50b53a38b706d91014c0ae895b27e2914),
    (128,8192,0x5262033116691b3dd0aa80ab36fa829dc4a56863927faa45750686240f7136890445e0a25d3c14892ab41a5e689d18dd8bf9c441e8d87713b8a15c5dba27d91),
    (128,8192,0x2e99827dccde808739f4cb19d1ed20e9700f3a33cc438a076972949ff2029abf5113a08bb335dd4bf4497e1443a830d2ed6933323c5434bd0b944246283108a795f)]) (by decide +kernel)
private theorem h1_22 : ∀ r ∈ [22], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 22 3 1664 from (span_join r1_22_0 r1_22_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_26_0 : Span 1 15618 26 3 1024 := rounds_sound (xs := [(128,512,0x23c6b602e12280d426809300c0d0804608309a867803445b02c99a031e05809b0c40872516004805c2903330168c3002014d012807428013a19e083820212d108a03821a01b0030c682080),
    (128,1024,0xa980ec13a804c004107612088f630b00b837a05bc03a816e06c804e3ac89e84440dd2019804c042005c316188c2530524157842242100ba08c086c3168d0e20101e813384180610c341),
    (128,2048,0x41670409e10348bf887500ba63912aa909032f604d0888816619b410e0122805809721704299907213c4078c02f05460b5a37b8268008018b0144403600740a6862a0029007b18564),
    (128,2048,0x68082600e00aa6019c004830512680a5c02e00c2187615d831c00d61880111415a0a2912201bdcc1a02e102e618f006f9418032e42a0088001a14e430b8268849430903),
    (128,2048,0x11a189802f01f742658a3303dc41942541aaa09ea0ac43fe8cf619a618f02b6853a027201450159040310a11109279945152e04dc15301c4228a2abc04e0f640a2a0),
    (128,4096,0x58061c460763684053a60a82500250613a22472428a48bc0a24506e198649ca42520808051831e4532642ec116c0626369a71000034281c081c022410345446129e48be01ee4),
    (128,4096,0xbd0054c34281764101c10b835cc150c0a84142a00c052e0094a14aa009c0288358a3150097a46e6068e30a40532923407fe51260710109e13ba08f432a050f6254e186815a294901),
    (128,4096,0x69028fa809c305e41a845c8172e0214124820fe645c9698358e020a03a80aac1c70321623fa05e202880ba023c6518e090c016e0810204e21bc07a821220)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_26_1024 : Span 1 15618 26 2051 506 := rounds_sound (xs := [(128,4096,0x7b606b458f618900dec316a09dc179e00180e5e38a038ee9ade1a0e501c1620871e157c00ec00020df831ee061616b409f8011061d20c8602043d080dc800fe48bc2),
    (128,4096,0x1b41082019e00c21bce168403aa0ce81840604a6f880f8a877e14121a1c1d8a0f243daa33c69bc618bc040c0b2a1c040c4c11300eae31b819c216640dea1c9212680),
    (128,8192,0x119c0372005e092501ad04b4e427d22bd808b4a340460a02c108344c82a768c092920d980710112b18aa85bd809846419018c80a1c861a1846016b818f40a5e088828580c9642eda1),
    (122,8192,0x5b8037d2129022e0089878952d34014b4016806b21ab025da064f4158c0a6a011c44b5803a214c0017a0028c1081330f084902c1e02f01cbe04a6c84b44)]) (by decide +kernel)
private theorem h1_26 : ∀ r ∈ [26], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 26 3 1530 from (span_join r1_26_0 r1_26_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_33_0 : Span 1 15618 33 3 1024 := rounds_sound (xs := [(128,512,0x42ca3a45c4da894d12620226e8afc4ac2a22a90cc84f624819493a458c84242b0ba89262b9561405d14e4d770638bc92c41d55990850f4256131905c41020c131214d0a6251103200841c4097),
    (128,1024,0x678b182ea059e2440b6f25288bf4bfc6ac83694a228dd26a1a7d036239d45020a86852ab34ff22ac4de27b08111990a1681ec59727b881e20184a426bc44d266c57444714182501c511),
    (128,2048,0xb3460b2a9c1174ae7e17f8d3f19b220684b20c8019cc49d68eca23020e82fd88f0295e77fc436ca388c34157cf1ac6192aeb439646a84d1a88424b62638475105f585c451c47d8ba72),
    (128,2048,0x3fa48907358f0d70f627e944f0c4d133d110f96224e54e148150a7ab839168a389374488214dda2924b690a9c179e43f1e87901755c8a3d86bd8de41a5044bc57d148b1),
    (128,4096,0x17ebc5b8ca5e9b7927891c8204817f90e1344495d21ca539e14f8d6d713ef1114110a1597410820bd22e7146a262f411113b3726f50202035408c26ec14bb112c21fa506e72815),
    (128,4096,0x34a41d7162c20da443414f2101a194b53e614fb24a6264811741386d13d1969514c13d7102d55a026834abb188d203846a8208a13ce7249d104d67424bb1975131a20e910c22),
    (128,4096,0x138196b18f97933ab2784ef433019c547831b1644fe14581ad125ea50bf1b9c185e28784aa61086299c59fe47a1421f1a611abf4c8026428210425b113124f2147114c21a8019204),
    (128,4096,0x13d941b8a292412bcd98fc78c8909eb8abb0d0b8d35276d8a01299c11f06f107b178b42a8782812eb48e7209c1cb341672431427624295146544d11a011f11)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_33_1024 : Span 1 15618 33 2051 334 := rounds_sound (xs := [(128,8192,0xb3913c18bd7462904bca17180ba64a0dc84e222c223f78906027cb76d90904c5d502653228e21a1d15302d191277a95085d3420ff210c0bd1d0fe22198159e8b278970424bb1),
    (128,8192,0x76d44cf0c1704544a5e414c808044422881d715fa109748376ad5c21962174c40ac2605141512034455c26ec11861284053022728116f4018c82e62ae3137f8884882ac2a5b5),
    (78,8192,0xe9188390a2a93c247b9822f91afc9cc62ecc1a5620b11027021e8459c8bb10876d01e610da89db44f9a22d52)]) (by decide +kernel)
private theorem h1_33 : ∀ r ∈ [33], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 33 3 1358 from (span_join r1_33_0 r1_33_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_34_0 : Span 1 15618 34 3 1024 := rounds_sound (xs := [(128,512,0x67921048c75d26386bcec602251c8dc828e445098128891e49f00c0e842c0399007046d4304090c098a0e3410f11210e402402a09c04cc24a40c30484e4066101083001c83651a0848c480123),
    (128,1024,0x180636107c3200aa0803072c2e42e5c33204a820605bc88d0ec42a84470267089c2913a34296644443c507318012134914a104919241c04f0082813251b11981750dbc01c814213584129),
    (128,2048,0x88840e0c4a1211c1b11f20956101c8e505080c9841ed06d890502a8769c83b845e091e472c251222e1176130883311321956144c21b04c90354681c25420720858a0cc024844552406),
    (128,2048,0x11434e29530caa4d0912d859b08487408966128b0e3e43502dc84df246e73e8e3600e42c1a29309ad11f2548a1844882815622e2128432196b5006023b435384dd221a4),
    (128,4096,0x3649e410186198146818dc125e401e26f2165a4280194e102248c40678107a4536a11e405415ac1054437617c830c0707443421552a56a022e406a417411ec130e105492943),
    (128,4096,0x96e14a04142139c478442a2413203f08198152ee24014c8415683f00768260c847a120a730848b27a4c7210342635526a3802c4444a826434d40256492a32c412fcd540182e4),
    (128,4096,0x10012881db871561b5a103a105c742631924990a0f605e210dc76f636d81696336c0852751c149079489b5847141a0204c803c64c5a6a16166443e41162abe24aec0576518e11704),
    (128,4096,0x9961cc0563ed4ee413c171a18582d041d4a118c0134120a0996047a10240d564f661396466a1edc28a014aa4250484e47925326174c1c0611ba4458177a1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_34_1024 : Span 1 15618 34 2051 314 := rounds_sound (xs := [(128,8192,0x11d073ca535298a2c28e242f152e6058e449c248c708221089429901378004c80b8c2e46713038d504c24252a441443c98607c214e157601c390d9840ac14dc08df991a00d821),
    (128,8192,0x110a12c109dc120fc239418452052996202b4092b503962cb6c318210580ab3806790b58484054551e66022dc1138011d0c7ec870e7270105ba0f4c8b5840a320620570820861),
    (58,8192,0x154211d139c5188b88dfe020d14090430cf20e151108979173032781)]) (by decide +kernel)
private theorem h1_34 : ∀ r ∈ [34], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 34 3 1338 from (span_join r1_34_0 r1_34_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_38_0 : Span 1 15618 38 3 1024 := rounds_sound (xs := [(128,512,0x3843be7c9afe9dfc2ba40f06d995c186c1d11a803ce4e20f3958d342c60fd08b99ddcae0b516c840c4c245701a91e451287b02089d403e40f015aa2486247712a807c40601f105880c03ee072),
    (128,2048,0xadc6218917316a2cbd1ff813b056a00fc0a09861465e85e516a803184f643d70824f2206e47c8bd8889464a2bdcc4d80f301c20574577893f352201c4902900b218a429d0afb0d502364554476a9fb0),
    (128,2048,0x18cc06c844139e225ec51e825302ea57b4279846f1a025484a45805700fa33a400d816d0932449f46d98bd203a2acc60b926f096609540c38b3903120ffc060bb7111d6a62410e89271),
    (128,2048,0x88263c5d048f1b106a90fd4b780ff094a494c188ac6709b610cc26da66f08e6501c70480156682055448080fd0b9a1bbc234927900ae105cb76ac2b000a2024e218b8f1),
    (128,4096,0xa33256316911837055112f769c9601126ef03993113353130f327df37f5005936590125021d18c5a6bd0189012b16cd168347f507a9378303f336bb022b324b452fe5c961371),
    (128,4096,0xd58168892b91fae11bcf216503c501832ba9675d3b9915af0a911593258d206b70bb40b726cb15c911ef36af150d221d12cb1abd3b150057044f226f04af2a3d11b1066f070bc),
    (128,4096,0x8a55891009717472303232751d10b37261524710b2f57230be91b21120540553103832f446f463902ed1057094b23a9532511f7078303ad334102b3119d40b31731258b34770bd51),
    (128,8192,0x3694145e0077126aa41440996439d30ef9b04cd8766d4f005a89ed40eda43f335e9823b50a9ec6c786df93804d4fa046916aeb17445f5e6eb9106a80e2541ba23594)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_38_1024 : Span 1 15618 38 2051 242 := rounds_sound (xs := [(128,8192,0x4dd50018150410ae235f035693d46c5da24bb108a8266c44aa07030760a90e4d45ea2b500ba9422483f60b5f31e088b8403b2e93d63fa81d34814640db352c91bc4188e0f730),
    (114,8192,0x2be8981c08660f7b298b9208440c6450d29a188b9c990aabb910e1b027e016a2ed92394825e4480e2b65020990e64c88263b731e98c9d408224ccb1)]) (by decide +kernel)
private theorem h1_38 : ∀ r ∈ [38], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 38 3 1266 from (span_join r1_38_0 r1_38_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_41_0 : Span 1 15618 41 3 1024 := rounds_sound (xs := [(128,1024,0x23d03b091a04e489906c00961365081102cdaf01880b814e000914d001a20d8433005049802a9c5601dd08812e806b00f444b133c01200f80961054829002cc81117006720e001a603443900fc03120300131),
    (128,2048,0x161841626a230f4612b38e225e476043582d6027a07f08be09c5060ccbfc1ce22e10460a5900678058165422dc08c09631024060c02e888a04f6c6b011881a311d84900004110101b004248ad80c31),
    (128,2048,0x82c70227020c416c5f4163c026823549500453074054d4596988d06d00858cb2036357c231880e60a5d177211c002f8b8108cc46a80110ad0175a67380c49a8b010e803013790b60),
    (128,2048,0x4e60da87bb811a0c4002b4b499f4a01eae91042883ce156814182f686933df0225292b138f254a1490100086c2c7c11dc08e19ec066b6fcc4a380dd3a7203cc2d813f00),
    (128,4096,0xa5f14430184204d05b704bf3ad4093410dd06e308e501d904613863056320da15e203201539069e163c073704b01189099000db2201610b0731439005bd174105a9286907152),
    (128,4096,0xc9327ec22d4122a197703950a4926cd10b60a8123ae7c3b047d31631167181e072805d11ba719620139211f0278431924350578199900b4303c62db19a806e819c846f601861),
    (128,4096,0xdb30282153b129a01583a9e0a604d04012f0a6a379104cb03142db2003302ff000610b8118e09cf047217c8079024bb0da9010a659d242c01f718553661711819fa46aa010b0bcc1),
    (128,4096,0x71c32cf25bd1bed027a17c95a5f1c540896065e137a14b805112a5c070b03da3c0e029918db022d050415880b750416203d1def0379401a2a4e29fe36c90)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_41_1024 : Span 1 15618 41 2051 195 := rounds_sound (xs := [(128,8192,0x251018402a9c4c0c0f12066181e4d0b60402632800ae4c10080ab344c408fb455364665053c8435c61a60bde096810fa81fba011050101361821c24981302681b60113e233f0),
    (67,8192,0x4a002348343a027108f089e420548025c0c7ac00520db1136b81628803e47af081b085cc19186d400)]) (by decide +kernel)
private theorem h1_41 : ∀ r ∈ [41], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 41 3 1219 from (span_join r1_41_0 r1_41_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_46_0 : Span 1 15618 46 3 1024 := rounds_sound (xs := [(128,512,0x38c4dd6ea85165edad02a64b103885505ae332d39aac2d68edd2889bc0c22b11b0a354412261482bc1596221f41fb09442220d436886d00a221029892501e415013989c47b43110da0fc41e41b0),
    (128,2048,0x2d6466c476b07b67fe2f84dbfbb6b2df0744c7bbc9034e6f6cca38add111e20fc4298aa32172e7dc4bb912d453a80cd539d17b12faa05693c88f9426a43cd39927a19207bdc5f889342f6239c12d89f71),
    (128,2048,0xd0de6e942306364cc44538d9724a623e4238a2cd095a61bd276a26110ea8ef45b79105401232ccdbd85a315b633d50f4b22d11a34d9500a9aeb1a4a229512d8bbd12d220540af83ff1),
    (128,4096,0x178b02b9a8b90f6ed08c913bd40e73705175f03bd63e704ed413b20097873311114b33481153d274d14d51357201500d1424f35f112b514d512b9119b13bd32d3036d142f402b10631),
    (128,4096,0x33741fd1647144b474d15c5162510dd40ab560b112f460341e9150d306f468914d7a14789036569171d4363186546cf89a561a710a53999336d1503498119992573289518457),
    (128,4096,0x551885b9f12802eba58a0bb9100898ba0439448b08588a38d2998e59a6a8c92a337b85e8a66a13e892ebadd91018c96d18498829248d5ad8828d2cb95fb01177702972783345f6),
    (128,4096,0x28893f6e14b1740b11051a32137c51471479111a91ea33003183b71d71fa17d7d12eb10091b6703f305c7194543494e3dc6cf3733116570d517dd182b484f17af161b32db11170e012),
    (128,8192,0x22bc9afb4bd110288adb4a43a220112aeeb39d903e60938360d12d5d0da424338fad279c88a624ad317883aa4c29a244d114ea26ad879a274f74d488e7442468f111)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_46_1024 : Span 1 15618 46 2051 126 := rounds_sound (xs := [(126,8192,0x24c94a304b41cf8869da6a609570006a1494591a2eb9a0dfa08cc543e8f033386bb4140af2622506cdc1c45e6e257e02e3fcbf228ad422c9a9c447ce0bb513d5a1c5d101a674d0)]) (by decide +kernel)
private theorem h1_46 : ∀ r ∈ [46], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 46 3 1150 from (span_join r1_46_0 r1_46_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_53_0 : Span 1 15618 53 3 1024 := rounds_sound (xs := [(128,1024,0x32621114c60dfc93e076b07a22b90ea816108425201c0638811aaa920f8496a14a035b04c02f422e014b23e61d820403b20f623d15f26c0380134c6f624006470f44150154881015c852202000d10ad43500cc41e3),
    (128,2048,0x1dd1c0b304a29165c9a82c8442629c90a828317680f949a0086302e824f81951be322202e340a081c3421a4b1813de0a714060d8816291440214c0b407001746404a1245191288012c06ad00902732),
    (128,2048,0x87609bc32706cc343860046dd20842c6823d82731a7253844f0518d84ca188a43d090637126a6c515f3981d21e007a4099bd877b08d3ac2dd0d8b593a248015c902d06b24c140888a180),
    (128,4096,0x81209621356045c07d6106051fb31cf1409b8fb2590056a17dd009f01d4088c10a478c1149f115e21eb06f5482346e61263606e0333367d014223231321054a250c155a025d30410),
    (128,4096,0x4c4b3a0501972c0c4e087353e5496815c3014a04040870031553c117f51202550c854f204706a9210d025e0878645f0552796e204c16f2084f39590a4948c0307b1a4c6a2c3),
    (128,4096,0x8adad397de78a3133363443075f241a28df09a791a69d0921de18d717dc186b705105662b40234b01bc28be026d49b842d3024f176c2af42079185f44610ac839dd200f73f93),
    (128,8192,0x1331090989c08c6b003438adc09c585fd055f028b4a190041d043109f20922a0c3602029af7c8ee0026605068845458aa2d9200a993afd5ca68432039b9a1698e02240c433b984100eca091f5),
    (128,8192,0x500c5342725a6261bcc985bf2437021b284d1c103ae09ad2d704a8c65fc318a08c0a30329a2ae065064e01bb05fa2030c006dc0b34ccdc02cb27f40bdbf9f0a224f0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_53_1024 : Span 1 15618 53 2051 48 := rounds_sound (xs := [(48,8192,0x40311c3a81ef08e8a9dd00eb8087482fea3b00631082ee258d80f1809066e960)]) (by decide +kernel)
private theorem h1_53 : ∀ r ∈ [53], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 53 3 1072 from (span_join r1_53_0 r1_53_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_57_0 : Span 1 15618 57 3 1024 := rounds_sound (xs := [(128,1024,0x7d20794ce4046099a98111a109145d10e2d8957104031045d644290997147d11a11bc466716546f124c88350904ab424d07d20a44f922048902114865a00885d11f542ca1f843e418e0601165c3540b0821403c8237),
    (128,2048,0xa1a0c018564ce08378aa6e3484b4d612883e48ec4385c0c286b16f6317850a8bc6463c9011145a2d640584aec86a0ad646a625f4500d8e12209481c877b8f5a6404bd84e8408f128224c906e8a0fb),
    (128,2048,0x7ac6f124567d66aa1c6368b9c2a1518092172e4723e84fe444caa347a0234a9d2da35687264cd52b38b53402ea3012b694e8193026752c708dbd25e91c4912bd75192aa4b09e739071),
    (128,4096,0x3dd7a2f2371515b73a1752b10ef724b15f7216d22405687442b28c079ad231e445b55d91600107a126317efa62627d0a0f241d91567107a741f81381158263e1240103c20ba15344),
    (128,4096,0x73b180c81742ce452e74344b705715644b9251259ec784871af438f43ad1939574c5b04d99925704a3a103845f315d62afe76bc20bc55eb2441225e18d95780508127f874712),
    (128,4096,0x32c2dda1c987b302497279243d471b65eb145d6a58d1e2a1d115c622899407d23ec81b5ba65a08c5c68188b854214e8176ae9a24879284870ef28a85bab2a952099153010b04),
    (128,8192,0x8a7a1b809b54869c13a9102251854ee07424a235309a0ee0ad10912a190585a293e103191aaee1ba905611c0500a4606aa27847840a55c49cd4692134e09cc44dda284b5038a1ecd51c880cf1),
    (128,8192,0x52495eaa14118560943ca09a21dc16a2242e1c144250025b4ac818938a261d78c08b53491ca2555748913e00481ca8d245f22a385644c2ba01184c10e9008e8ae52)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r1_57_1024 : Span 1 15618 57 2051 9 := rounds_sound (xs := [(9,4096,0x5ac1d461)]) (by decide +kernel)
private theorem h1_57 : ∀ r ∈ [57], Handles 1 15618 r := handle_one
  (from_bound (show Span 1 15618 57 3 1033 from (span_join r1_57_0 r1_57_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_58 : ∀ m ∈ [58], Handles 1 15618 m :=
  rows_sound (rows := [(58,0,[(128,1024,0x138a2e8e4ca3f0024357263a29ece23e486f2aadcd839242301b2c23720b485423240910a590a510f5bb4fc02f1c3090b84b442b84c8132108a42a284e41c8c84e2d286020f042e1138b78543fc1641428428108830a06841ee),
    (128,2048,0x3353b021e0c28fa10f4c98d687f9aa31a40b7297d12ca786c87d9140533651b0440905c3b1842102e105b3227e437c254059008c6723c73c9f012074f083f08a1529e1644ea52839686ca1d420785243aac1),
    (128,2048,0xec46bfc510f4f9b83275410fdc831409799c45a0650a98816fa48eba866713f5dc8f908fa0a4b7c0ee85da0142a1387fed152a6797c73c9b260021c8146057a0cb0553c36304800ab8d3e480c16100c8cc),
    (128,4096,0x76882d031ac47d9995a42a35a8f604468dfb256b0d3ccc68ea16f9327834e7bc17c621e82da66ce0ac23b82f6c2b7109fd517c8b842a2481b0c6fc23f1a2b8e1ec5bc2e8bfb773b6b524642d329f),
    (128,4096,0x4cd54c20e4e73ab18f7b023ea8894dc392c4fc751de30815072280379d45a8ec887cfe356421483da94a510b8115f22212f414f6a6de9624461e116a41e633d873f6259407f27492a03a4),
    (128,4096,0x2df1e6e3e6f1f643ef9553d5534325e15ee69f109262d0a0383528e575d0e4e11c210fd2006dec1d8ad5041122df39428a443c3e869880e886460295041b092c087a7220f50e06393410f),
    (128,8192,0x1ce163fea14920d388789a923fc2dda14aa49e289f9b39cda4511675671097a15b48b100081237807fb03860ac8d4c11bf096e12fa01849dd4e1c23e09827eff233e960473810f4fc13f4a4191891de9287827e9240),
    (128,8192,0x370a4630843215761a82887ce788fa67056bc4fd89d2858b3765222347282a6417ce589c1d5c02192723d32349099cc40893c661c0287e0882614e933a689f9e3253084ae01)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_62 : ∀ m ∈ [62], Handles 1 15618 m :=
  rows_sound (rows := [(62,0,[(128,1024,0x1914a415f34b451508ac19f179c1fd14bc061067c5fd3754559013c8ef150d0bd2634067013ccb1034446102dc07d41e4803012c0c140640db334c42100a44a9329401311fd07f403d85f001c02100f440300640152),
    (128,2048,0x210816715fa0f2c456802309ca056c0b2934b057244d4911940f25ca65dc105926b312e209cd70817373b60bf4cfb817f20360ba517fa237527e250d03bba87252200c441e899503a6038c0f1819d0),
    (128,2048,0x92416fae830fd6a8cd26c89290d6624948688e35123a0164743930b16b625455db903d757a295c45b84a1036a0d949fb883701ea8cf4e80924b0a56091450c808b2b5a948d5fb8adb1),
    (128,4096,0x3af561717c9071b128113e7641f112f069d5675041519d50113003b20d11249086108810995039f0233444d62eb0673106512ff44a3023501f918c963090539207f44f1147d34c32),
    (128,4096,0x7412d011ab1553b1cc1319502e53437181111d51ac93a792a170ac303b513a12b39010d136d00cd161b04992ad321f741a5335b100d5693079d221900a5099502e74b3b16f90),
    (128,4096,0xdd1309003d114755710c07188101330a870387226317f50fa32baf29d10509166f22ff4c3116572cd3447720074309027b590b139f060d18ef03f711bf08e315e5303707bd7),
    (128,8192,0x868825741f8284b510608414d942e043300a883a2c05d28deb53649340c98fe29d3081b90e041fce619f161a887c504f20a5920d39409c52a2093102629004c41621063185fabdac16f628b94),
    (95,8192,0x11ed13b690bdd979a62650389882b5065e27b528e288c2c4b5a869b36af8078c101633f902fa83aac530a40190)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_69 : ∀ m ∈ [69], Handles 1 15618 m :=
  rows_sound (rows := [(69,0,[(128,512,0x608f30c50718b041748b48a2e8ad28e0b24a9e2ff4109429d543581c320246568c6d649272012263178222890346f23489108c62322040a614b821a239089843c22c50708fc48243310910e086a21b2),
    (128,2048,0x1c9094f1b144084931bb5311da492049f080f10ee82a85f81114244e90f95ab0bf8276844f560523c011142f74503a17370be8d8844c909b269a23b486b897015344b5505eab38154421bd48708e02),
    (128,2048,0xb6cbd6085125502bcc51c89318c7e4b308630b4d120a24049c48b9329c423d46fd12e815b3078c62e42f112a6bbf966a113440be226c57b11df16cc2b304cd09322685ced86af086f2),
    (128,4096,0x921759251e14384a9a42f315b82398127e156027ef264d236221df118c121f11e81012847443c518ff46fe17ac10c9111c11aa86f3123147e9772f266e70ce10a41522104110e97),
    (128,4096,0x6c04c35aa658440105122f7104116cc14fb2d0a22074b9f158523f6410e1522114f4954244023dd1252200e11cb1758524e260523cf12ee132f2a3519aa135c40a813cf10171),
    (128,4096,0xa0a148e824c17f2b76173f32707108118275ee45ae22cd517224ca715ff12ff59862455193b21ef421fad0a7b0d24a353b71954210b18a312161dbf296e10cb2c1ade1b10864),
    (128,8192,0x3f2a9f448090525c53178aca091942381498c887449ce623e941a52cd7c43fc81f151290977040ee46c670dc91e188e6a300528a789230647940691094386b440d222db24af8b710409c8e881),
    (43,8192,0x9905a0242b711bb88d34490c312b40e410d5d089442701)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_70 : ∀ m ∈ [70], Handles 1 15618 m :=
  rows_sound (rows := [(70,0,[(128,1024,0x97b9e64d98cb6258918a241bbde4be09474452710dc607042dc61130453145dc553503c08741add9512ddc6f70dc539702502d400c4c90414839136c02172c4827521d0a540ac40540cc02d102482d5085c3910b440f1),
    (128,2048,0x74bab342eeb24d1de94b319ba2095db6e999496620cc04383152876436c19ca9bfc0062075c6d834b10c226cd509b91d67ce0bf4036a08f171ae54745bb8a5135a482dc1c8a3b4553277d0a5ba911),
    (128,2048,0xfe68ee464a9513cb9a377cb8ba3e70d2a8fb4455a75d4187a7bc10f892f740e0655689945377fae29459f83b7790e8ce5443ebb91a12e1ee1be881b78160b672c88ff91a2e7467790ffb),
    (128,4096,0x37fa8ca858d8bd9a3a9ebea93f04b0361136745afd61bb4d5707d153f16111549270b1573437541ef21e25240ba5fcbdc896c53a4581c40b45af51194a7916886d827b96f57511d1534b10b77),
    (128,4096,0xe162b9a3fd10c9fdd1a1baa9e780628e3c8a6e8601853eaac7bb4c943092fd2f615f04a1b68d27a7503915cd17530c87150513bb447b13e11375425d1203466f73cb757346c379695),
    (128,4096,0xc35185574ef26d311b31179d4fb0ab9094b74b516332a2115d17ed118e5b02d16dbd80d552d45f943ed1fc311a1c4cf733f02977af313bb101b817d97ddc033277158f78e7f5),
    (128,8192,0x1287605e26e72692a22a5e136e7354502a38650baae7fb70a690e650306ee4f296288f845912916d210f9168dd4ee4f63271390f12fb95b55ad6cf871351bbe2d077220f924988b6d50ef631051),
    (36,8192,0x99a8993070689af524d2e2034)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_78 : ∀ m ∈ [78,81], Handles 1 15618 m :=
  rows_sound (rows := [(78,0,[(128,1024,0x28163448d123d6ec3540cebd649d4ad97de46129158ad008ccc500bc1853286157036418181fd57b623d44d240cc8f941d46d82cc895804d87d52ec031808d861213cc7d61dcc5b319c85b204403b20ad41f60bc0316),
    (128,2048,0x173c15290855aca5564df2851d3632420c974a9e1284ac83c7fc37b42e661ce2594c100860b7564f818b545e67f4e28816102f32a9c9e098f7533e67640efb04721d2479545ab17bc406064599298976),
    (128,2048,0x646a4f422a9b77586e7d543a48ffb7e6ecc0a4e1c330920bd4827b60b04767c6c85d8521073b3b8c1ecc047602e5c3c90184bd9a9a18755ca966599da4fdce7c92db6b324754c0283c56),
    (128,4096,0x33e921b948faa1c984490ec817fc98292f6808f956ae2fdb5b7809ee3238183b30b9276dd34834eab29c1c48390822ab4f19cd9aab5a904942e9b54846491f14534e5052d91d5640f6),
    (128,4096,0x6bcb56f9102a8adcb899e11ac98858e8062e04880f6c98ecd4e86bfc3c88191ac0d82fab00881349032b31e853f830b9e898ff157015b5be701b788e9609b3811b1610c3d24f13),
    (128,4096,0x1efe018a1c3a63cc8c7f9c4853080ff9c9487b9b28e9911cea5964daf10ab1e855ab1bf9e5796c9a97f8ff889bfcb0811920306d3098f2c9b50d9569727b18f592eed347f2563338b5),
    (115,8192,0x1ff4e392431101d98358c1f7649bf3345dd0fd658a076133ad80d7f038e02d1865a945ace06602470021804055b3e4a1b5206940fcc062d0f129f1bf22eaf1ab60c1a62e3b)]),
    (81,3,[(20,128,0xa02c1d91b44418a0882)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_82 : ∀ m ∈ [82], Handles 1 15618 m :=
  rows_sound (rows := [(82,0,[(128,1024,0x2f492624284fc2468d1d544060c5017e2c1e48120f62420cb4048251439e4222400d208a8249686088c0b3042b3a4420209a5048395483038e426c19a4a4809bc01b110c22a314c43c8870f904210c004ad108424607902a0),
    (128,2048,0x9c1a4b3932183489812402b1808748a4067b682a0818291b09c24aa850082111e9244423a810505166b0682688cc0e3e16f1c026f0d1f0b661384ab738d208de21742d9847b096e13bc87d10340ae25),
    (128,2048,0x1461029536a8990cc8234817605590c0844f8236097c62cc5407b17fc1c9e29388e89a2e3cc820842e402330a1e432028e8878f0e15c21c85a139b6089023806a61302175caf7930c0b2a0),
    (128,4096,0x9a245622c40d5e11f84272de132417982a90183a23f008a0435424440300c8aa79483fe6d443dcf991406b6aa950638b43d860294a906101459087b230ae212f109200c63098c18f10825ac0),
    (128,4096,0x32e90f635ce0021858c9c4b29f80736136c0bff20281a500a09bc26470ad20c740dab220d0210096b189610fb5279f065c4155676a83ce6a420379298c61066a3d81516738ac2ce4),
    (128,8192,0x2e20675386488fa2e0a2b48c2870841a7810b84217a27d70a5f84199a2ee3759388485578a2e41171001c841756370a289205b88f87b39a5089de1170080bb5849c14613c64a2e848b86cae1),
    (93,8192,0xeac135d39458157029246429403f07f96c954e084e878896c5a9239c852895402b5d8664480b810c918f0514c46045ec832a813b29f9a9fe002e82)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_85 : ∀ m ∈ [85,90], Handles 1 15618 m :=
  rows_sound (rows := [(85,0,[(128,1024,0xc7017e15cc21c940025105f8ec82aa925c19580ab0070c5e01e8da501b07fb3223101d6c2c8122a3382f24bd5bc0b008a01c4c1b347800b017c08962eec30003188e302805e41240579087000015801c303401c50e4c1c0),
    (128,2048,0x1d905681a9a8bf665d99c01fe966843c8e207ae06101fd383461e81032090809157e013f00e28166035681558670403765f20700fd025261f602d480e80c706786d7858c81051fe52008482c823e0c815d95f),
    (128,4096,0x1d009200a981440c04da046a2941a0d8df047e4176816087fa451c4f009a02448263113281959bfd4afd83ab88668ff08701c6047b94b802b4620b03b2274c02093207016930d204eac042021a31570),
    (128,4096,0xba82658c799481198424864a0ad23501810761ada80f84fd59aa801b80a9823dcd0c4c4ab0e995f35e135c06ed0a4b95c2e88f005e04f3724508d1116f325608a2671800e2013160810),
    (128,4096,0x28b9ab1060c882983c301be3f86802dd0fe002a81e980f802bd45bd068c9a5e8ff7d3022861900af6702201d10a2032e00d49083e68cc30da06d31481058269e80b906ba006974),
    (128,8192,0x3f684346bd3630b2b3580c18032761694807c1b506421187900508a0964a1b1573804840512a5a7915603352418c10ed00b65141002c0cd2806327056898e6442e00bc52c39129e015d5),
    (78,8192,0xa900d38167c459825e33f00a480098d4920d96a2ed04bc01298ca88337a831219d3c875a48d3b0df085e6027201d00ff)]),
    (90,3,[(19,64,0xd1a8010280b8042)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_97 : ∀ m ∈ [97], Handles 1 15618 m :=
  rows_sound (rows := [(97,0,[(128,1024,0x514c066af025f80e003d68c91e74ae266f67e485b0754d1208a59ef37d848221d818460c80d314a005815bd89c048402bb038cc6625000f030509a525c073233604600960920168c2c309c04620e8436005841920cc0010),
    (128,2048,0x1964294cc5a888877f8efda0af3194267831403fb03c9b264c518107658a0580e1b0a1d17dc02a828acc0921eb7424919e1b3a80f641b560d301b864580ff8176382a48505ad9acf001a0ab4c68819e3),
    (128,4096,0xf1015001b34097e1d7a430586f604c4c876426825a40d5512e8892709d02008155cc44419e6d708e79b529fb0ff58c52e7042a07a517cf0319154c073c9490610c100000318141071852b6015331770),
    (128,4096,0x44485ea15f71d03430d5a031a34c9d163cafc75e9151f0bef387e035804eb0046390a56db35be3640303c0b6e051d32dd6b7632dd0a30e6d602f22aaba21207ae62a46549015a626a0),
    (128,4096,0x1decb16429eeda2c38741888ece0c226529013e4220c221c387cd9492765808cf790380aca9c22c0d19818741e28cc2020b06f88978aa6360866012fa4a0529ed9617776d0990913),
    (128,8192,0xe2628b39ccf0f79570ccb4c1cc04deca4b25090136234239a1dc50866ea4445214940088412203459b20900e423fd0ca0ea71920c80b014ea2d37608f08c898f92a942069633f30e01002983),
    (24,4096,0x4d2328317d89c8a338e52cc05fe00913)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_102 : ∀ m ∈ [102], Handles 1 15618 m :=
  rows_sound (rows := [(102,0,[(128,1024,0x13414b344d50d8a7c92d867e2ff07256b13914c0d580c10d63dca1b310c7f89a035c9530da81ca63b91ba68d80d6056aa32414902e408a98247d1552ccc4d03a4023316caf8fe454989a0248087805905640e9823214b05e77c136),
    (128,2048,0x1acd490e54b07d613ae1e6947b082a683c11482b9e0a6094c039c2ed3afa1697a37ca531ff234e01950f370a6eecda081930827ca25857989d540a4f4c886b0d135f6a17e12ce0d13536a1ff95398af3),
    (128,4096,0x72986e99b0c135b20a9c2e9ac4818c823f9aa89badac4494f06533dd31935883b21701c3251d24af66f12203002b21d30847c65522cf362f5205e0e3077f873394b705472443367f56916559202f2),
    (128,4096,0xcdf5be32193042583d32ba151ff25f9de57cb6ed51cce8c89f42fec880e01fc8b8d92f7aef6c92c154d452cebf4167c982c09f4082cc78b3b480c86ca854c27983b4917a94bf99f5ac6b8ff),
    (128,8192,0x11292383d8eed4a2a6de72482982d60b066fb587d9b01e4bfb904815e6b45030c9934caf8fecc3020b9595dcaff3dbc27bc931241f9b146a3f22ac073f941a47cf5f218730ccc18c54c8e47cbea6dd36),
    (128,8192,0x80901fb9a0b55f36aa3998fd93c4c808264ff8759e109c98b63fdfd72d0341f04590ce8469426a2ca5706db9957d45ea10c135c4807255b3a70ab08c9c3854ccb6042b5008c9fe4dbee0fc1e),
    (4,4096,0xc235)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_114 : ∀ m ∈ [114,121], Handles 1 15618 m :=
  rows_sound (rows := [(114,0,[(128,1024,0x188356cd8806a096803222380b60c2014e032008e38394e62398d94502009424d0dbe0608d000430ce020e8d2a353802c505095a52800fe53a08e6241801421f006e2340c2c01b881601a806200b0c142020822303941c0),
    (128,2048,0x30d196c0154587038c05cc27904e202aa027424d00aa8c771d083350a028c7a04b453e0554080e1bd420f8754090c0254500804e81512a1e381802d8946287030d40ef81f01c2420a40a10cbb29000),
    (128,4096,0x20e0488243004965164e64603202398285c267682fc082621f600b85062002c006a02b023d60976c0c20880078e327e0896322055d2279a202820760512561c040c33bc541e040601be5442247e3),
    (128,4096,0x38005b0512e329866fe0ae220d4021ec556320e0c8c692224ea35380b0027405b8a0950563e212a359028805c8028c0261c061a2380038c34de00d406a054a0b48e536835f659e80),
    (128,8192,0x3ad1970018446d7e08d4116d2c0ac61242508011481f8408781fee2c32aa18538889841fa50161ac3892446aac37c301d808f8a407fa578d4c005ce50701103000b1038823051050191d808565),
    (90,8192,0xf5131d012e847ae523c011f029484458019011c709ebc53df70456002b12cac003b00e0c53952c74ac6bc4b9e02e319c6017c80dfa3)]),
    (121,11,[(61,512,0x52085185d9d38463b28358028c2e257ca0995e83c020203a4e765b618807a435825305210183861b0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_122 : ∀ m ∈ [122], Handles 1 15618 m :=
  rows_sound (rows := [(122,0,[(128,1024,0x2791b21d6823a0b101a811f047a06804b819488f032301e6382882a02184a200d011842d81961750130118802c30a88fc05688120311c0413e008e51d808613c202802fa860211006a10a80881198022110882430f80120),
    (128,2048,0x2dd1c5638903d90338011849102f19b811d8c3bc033194d009a24ce01638a61298824f00010559022227a804d84bf022e06ac2cf08c01b8e16986470556343855d0507105102f00284a1f05bd008e4),
    (128,4096,0x1e2298a271006c20284165c0804031614001a863582093620b810c831a817a21276527800a2045e07983832055222de1822022e02e0166005b418e4280e4332741803b037d2536e069c03ee67b81),
    (128,4096,0xf403c20d3f095905f1072d094602170e78021b0120117513f41d7901c9088d2ac114f284167a0bfc0cce2912036e542225602204327607580420243a009a69ce03e80bc2674e13a23),
    (128,8192,0x2808153843dc41021aa381fc42e3a51471a0881460882202cb0bcc860f025080333031f04048c5e60478287a10bec200e240a20c9202f06d1637a80209850d82284158310218426c2eee2),
    (66,8192,0x3d133d81ba8a5f6100401f30d7f8a7ea18fa3026888e4034a25b21bb48576569501)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_130 : ∀ m ∈ [130], Handles 1 15618 m :=
  rows_sound (rows := [(130,0,[(128,1024,0x1387661c6e161842e43480f62a52a327601204513843421e842abd4d5130c04338b42ea0a24c7de017f906875e841e042142a752b44642c9ccc72587f88446c621ca3421b08532109812105440c00a84fc3211c9c3c40f9c36c049c0c2),
    (128,2048,0x12f1f421cf249cd4dc8c37266e4430ef7995e0eb61a48f83094165f019fcf20230f21bc95646378a49056a55e812485951a2e215025daa6609804744c64897748e273f0861855713f0902091e0521aaa),
    (128,4096,0x29d018d819c1de782310110848d1c041d92869b985304f3197e8c6489002a18a88b1cd01d6a920d219c887a221af43adf10f0aa18c6415c707e076ad2b262ac57da8222a88214c2306c73b2717a14ce4),
    (128,4096,0x20619661fe24c0c54ec3025a0810029883d98f4c84fcda04b418d9a59c8daa0b7d0ffa160b81162926220b9918663e2b10f6864d1a40e4169ad1b819f613a896b4285413de301e04f81a821),
    (128,8192,0x4a11af58c8582a562276524498c30307e711d69560855892122dedac494723c7887ada9d944abc8423a12f69032c990c79408ca08d1a1f9d6202e9a60bd303ab1158ad48a6a739e511404c5da7),
    (44,8192,0x1a10cdb046a041ef31b6200b4c84ea0cd0c05151e424f8604f10f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_133 : ∀ m ∈ [133], Handles 1 15618 m :=
  rows_sound (rows := [(133,0,[(128,1024,0x102342256bcf7029f92c478ca6ae78531e070893e02bc2232d32cbf26259c64435316668f0b1a2f9abec215b2c060c98624b018da668209e495492068658fec80982c84d41a23fc5892a8c7f61c8c4b306985b10f6c10b0c70193),
    (128,2048,0xd684670844f08c2765063fc66941b16526251159b1215ae665cda4e136964b2309da840d36329c756d8654af58128c042dc59b2a334a2b8e9951a6d666f312280e9bbd31534d3d80b12f6103fc1d4abcc),
    (128,4096,0xa3053c0c06498cd94205768f7ad519cb9d71b3deab83481f4b2f137d2404222ec998a05ab224496d12f708385bc88935b014a1325f86db384f6570c0d6547b235518b343bd34a1c60a614a3169b0f7b),
    (128,4096,0x1a5acbf59fb27e084bc8d983dc87f6a267a0d70953608781b9b20c318039123a1bf92cf9a5d2d961c4a90b613128991b3109d91c9b8b5a8341930291b4591f226365e238f66fda21a1b666),
    (128,8192,0x33f90f267196764b1f2481669bc839b147f6ed7365f632d24060ce3530f718e698932658c24c4187fe50cc3fd5757192475389b60ce2a25fa388bab9847fb4a192024b4d4111880ae915f2cd03),
    (36,8192,0x4e82ed732018d159a6f0a9c1150d93c64d646a7361)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_134 : ∀ m ∈ [134], Handles 1 15618 m :=
  rows_sound (rows := [(134,0,[(128,1024,0x28d049c64f04f44750394687405c4a9115cf23166424531c450d343413916140810734991043c8fd00cc02f94cc815660c0ad12cc17f10f40611164003204c40f03644d30094c11029cc1d31ac46d20c4c2f30f402b00944192),
    (128,2048,0x1f38067127e28f4cb4a5a106b202151288e5b15da00d41c588e70a7a1554a308ba30436493c0008173502e21e42459351096e03a458e8009579604742638349079e4ebc45c8399312600240a0805b0),
    (128,4096,0x9d7121b4413344b140501af31e710a7344103850913190f537f256106bf40311515100902cd370f5937034718170423940508e5305513db3089100720b9283d337b61ab128141895777321106910),
    (128,4096,0x8dd4bfd0d9b018d174d044100ef42910d7102d71e7b30f9019333234aa33553191315bb3431319718f7219905cf01e1083b1787158d4051206714d70573631f12f730cb41cf00df0),
    (128,8192,0x1db449d2059511fb880bcdaf2228b00a9a97ed06dea149012284464d052128500acaa34c07f60fe70261a0abc14d6cec7279798d8d50162be52493b1c0444b2838f107b8a46c0e360ca91),
    (34,4096,0xd91669b0f7771e15d8b270110bf0d392dc1204d1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_137 : ∀ m ∈ [137,150], Handles 1 15618 m :=
  rows_sound (rows := [(137,0,[(128,1024,0x3e870d0b8d0a490a102019ee71648f1176591d32e816e43fc0e15a64d1229018cb0990c000236d910778576223417c01c1043151e0d500d806e30448ce0050ca610ec02f22fc070107101e0121067112c0143018442000c0282),
    (128,4096,0x824046a2384a47c40e3146f55a9307732a306dd455a012d10e41012062812a806513094159035330167026814ad33f004f7505b12b50504046a318204aa30cb01e6023523465460218443b6008000e7108c02741),
    (128,4096,0x5a505190920067819c666d1516f439c3a6f10680a3f4a5869f2530443f50a4f037c824c014ac41f23f8940370ea727e0407080622bb539a271d02e29089645b80e60831109c0026540b04f3428e0),
    (128,4096,0xb94083516f005720f6210ce41037d9f1d821d7357860bde1b630281046a0e0336803ca32a24183e71ad09378515666530d352100022294b0824231123bf016f86f457740a47e1a70),
    (128,8192,0x4bc60c8133574d5049400aeeb08e19c619d940808085205ef03b7952c222be369994794072ea15e060488dec0b200f0e22a880bead9e8918714ce033189b4e084a70de282c49e54c9333),
    (26,8192,0x25d0f51b11b361aad84f8a90f081f32069e92210f11)]),
    (150,5,[(25,256,0xaf03724125b00b23b05b0410172230192)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_161 : ∀ m ∈ [161,162], Handles 1 15618 m :=
  rows_sound (rows := [(161,0,[(128,1024,0x4511d898729344611f4c6ae26744292b0442c95287384438a3f30e8861149c61d26045db15b058113489f211f11214630d93218c4e512b853540e08a9139840710dc47c13b0c1a116c407207046f20b884e10dc40d103c4131),
    (128,2048,0x189169b22b03228a4718bd196c5b3e3980da91d36564d4af08d2173a3b6c4a78c002ca68264a9b10e510a839752768c2910d42638895889217a8273c4f192a863bc814c522083327b83014633109e3),
    (128,4096,0x2842004439b149c22ec27f22430127611fd106310371126224c10e43628460a27df181a4283203711ea194612ac14a6101318d514b3278e35f519de244d35fd26713206219012d8161816dc52442),
    (128,4096,0xd981c62286414af484310e511791dd513b359c021c6119a4a001a5845f517e72b351e1c51c6133813d2387f153214ab1d50260a205f40bd298b13372b3b13fc10d76b0243af16eb1),
    (102,8192,0xa5f304022c1449bc493d10659145c431c4c1624972204865da2fd721deb08a053aa421a10c08873053fe624d13a01a52554582974105489d0c891c66993)]),
    (162,3,[(14,128,0x3a1bc114070030882)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_177 : ∀ m ∈ [177], Handles 1 15618 m :=
  rows_sound (rows := [(177,0,[(128,1024,0x663b985cb08293fe1aac6dc03255c339231f5980b0ce7c200c82e11fa4f62b826f6135931278da22d7a55649fed2244ad447488a5558991b2620fc112e042524852221b04da42dd4c951ca0ba105c484219505d509040f202ec32a),
    (128,2048,0xb56278ad0516ff1b1645794c295f61d8632757f4ebba2c8e545ac71955e8e083cd0af88a2a21fef10740bdd81204ca72087a84206629234888dc0706c483cd78a7247a91291f4d07d72d0e138551ac70e),
    (128,4096,0x2e4440bcb5c1caa4621445552c6d495442921802e87697052d388ea04b65c17781e88bac6f4089cc675c9096cc4690e866269fa7442868684624485a0c45d9288354553887975dab191f9262557130f4),
    (128,8192,0x61418cf93f780683185c7f6c5115d911f431f4076164a2512b3d573e049d6ae28ed1e13abd0a787bcbfb7b20587616e17a22aa5f9c904fd644e85723ef455441704690a78453d21ea8982deaa5b0474243652),
    (74,8192,0xb62498f1610bd3cd0aaae49228a91365c8fbdc565d44fc0ca845cb5e394a4d49d683e070e29f187d0a59adb71c7642)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_178 : ∀ m ∈ [178,189], Handles 1 15618 m :=
  rows_sound (rows := [(178,0,[(128,2048,0x8042de113e38887504e301177014a971881f8842221636e402290fc08de03f0228107a0828103c2971c3602343174c341c0f084e2110255807313f1f4203845400c042582180c2400cc700c201041e00903114e21843600421048412100308300),
    (128,4096,0x4d411b046fe169c4210255298886018315c01a405b014c20210419873d8219201e635be136c340214bca21611f8128042829250416c15ca063a105411681592151c00e013ce10f27210442c041a44b470f661ce4),
    (128,4096,0x45318c308be230060de1c40395a385809b10e450ab655ea21ce0aa010f9d80144160c940211f8176256d6159a1ad442ca13f665d6376888e81abc25fa03b4297413a44984114414ec01c443a610fa1),
    (128,8192,0x3889415080ea11793b3c0219c84d6736c2c45983fcadd440df687f8d4d423cc41a11265120ac0b82334f08d4108888dbc65102a56a07e8e03c824a234807fb6f0c3c48bf41300103a8c54425e6a),
    (72,8192,0x97209640509844881159028b064508e46162d3c4295230067476002172891c42c5c76aa536484e95aa205)]),
    (189,3,[(13,32,0x5160e4de2f1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_190 : ∀ m ∈ [190,198], Handles 1 15618 m :=
  rows_sound (rows := [(190,0,[(128,2048,0x66ece44f7989f2562e7bca7c1731862d8c503ba21a5e24745437a2f7a427439e98a91f0c6803f44fb845210e61cc44aa0e1b22e00848f873118ba094410895721e2949f8cf7053403d028a8a5a1fe80b745188c31097423483d9857108620a5c10d8117),
    (128,4096,0x3d7155312ff1537b21742e34375880b51e9128aaa829a47d5f4ff9558ad7c15ce807a00e99f141224773f303ed3107716525ecda282e651ae4928c12acae40c641cf81cf43cee18764ce225e40ae44a25bc3ac879518060a5f10da),
    (128,4096,0x7171dcf21e8ca43e6c49fba6d500a1068b13f0e88614ba32a274bc6c83d09e4a93f2b53fe2475596271ae7ce89128f6e43c556902c48dcdfaf58cad88e6a22c89af887fd101a19fab9aa29cb97eab139af3c379ab4),
    (128,8192,0xc1145f2f09f4480a0665763fbc69e9b3a83c3854da1a169bba8bf72511a108ddd12e72b15dd987474d922ae11304d1a35cc8a53d092a54336378ba0487941c49a2458b27ed0b478aa18b485e240690),
    (54,8192,0x150d5788f5e0b2927d7875d204f537a502b458998084614302954677a4284b7ca3496a6842f2)]),
    (198,3,[(12,128,0x61283014118110)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_201 : ∀ m ∈ [201], Handles 1 15618 m :=
  rows_sound (rows := [(201,0,[(128,2048,0x90c4aec843883f720830f444011a7133648704310b358360a39c8fa1039127626d9c208994710643c9c4f10f1d840bd4fb88d7421a27b14fc212f10c6211c8011062407241584761080204681dc45410c35160421c4179003103ce11c40708182),
    (128,2048,0x92e3d9bcf42e26570c61a94f113e454d841d89052de1687958e022a448d50aaf0a09288e232456012f92328488853b26ea45d022e4582aa512ac690f84d60ab451f081bc80a203c75342b4883410994),
    (128,4096,0xb58136b1add72c680622d1613204294125242eb8db610f8237a10c51aa01ced152176d4210411d3ab3f5a914bbd10cb76ed13f010d4d374168713fc470183921abb56d11233418e1599729a16452),
    (128,8192,0x884621aac5c4644a023ca4ea84dd449c080b460a44e5224b1a04394fc48b0a24871084888042a2e40208967c5d86842f10193a02688cb64145028110f452f62ecd27e84c41ba90c784b1041da1),
    (38,8192,0x3220bbd085623298155c885d913de4c751142a416341362e5b1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_202 : ∀ m ∈ [202], Handles 1 15618 m :=
  rows_sound (rows := [(202,0,[(128,2048,0x1b00034204aa2b0084460c2249da10aca80a857c433b0a4678415046f2ad013fda8e108938d614e473c3300f061b942184a009a6719823a9c0920e441e8231a825082430e422a0088205a001420c10660878013081c8436101870b4a0b040920101),
    (128,2048,0x1b676546761d56422e5fa83c987ba4ffe21ec1130221f81e28542139c271c402409e87270ea41d749c691740caa72ac82a91203d9a68e843d4404eaa42c49488ae0186396043e2308de23a428eaa3c084a1),
    (128,4096,0x3271cdb0587b2b981411c97861f125237259f05842b8dfd06daa94906c5901584941c5d12d490d205de887d851d6a11bf0948399b027010840975084e158b2815000308f601d72d4724080cc40cfe10f),
    (128,8192,0xb1641050ff54d6a8606418c28857d10ff33c44758c8892c00a231548301968812025c108c7897c028fa0585195cb594425c410fc08511e16c3fc6102b16459b08b1103a8425c17d309772036d2f1e3),
    (36,8192,0xa9b1ad7a12282f5610a521ce1572089c814da6ab82126830fea)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_213 : ∀ m ∈ [213], Handles 1 15618 m :=
  rows_sound (rows := [(213,0,[(128,1024,0x2075e787e720305f712655a124e08bd7ec23e14a4079c83a45fa59c852019a868d42d0ac681744d812244f022915ee2158463219451352c10c9e171053b47092542d841511884d810a503c222746b41d4454206940310690061),
    (128,2048,0x37c920410c43a3455429bc8c643020a3c940b7c469688a4024282a382eb87e7294c138882e91c50fb346fd1bda084165752e694b9506d2c717ece19505f8a4043dc4c68a2f0c8016e283bc88089074),
    (128,4096,0x1c368bee812aa0663b977cd45fe98771a1015c4834ab6905846a75e0649fd05896cb92d2224912444bd091fb82408ab081e2a728d6e28fa11140a5028a310f0d7204db31759c5427213b15606119d197b1),
    (128,8192,0x158515c26fe57c18891b5750427b21918c7c51621102317eea38e91d86ab5b135211612e36448df46d5209fc8532469f2020b89304dbc8957561c96f3ca8bb1c55cbaf7d202592409165484925),
    (22,8192,0x76f54cbc60dc29c519ba12cf10d00a0542)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_218 : ∀ m ∈ [218], Handles 1 15618 m :=
  rows_sound (rows := [(218,0,[(128,2048,0x6d0d822a182518a658616002023c90060e0220d635a002d0cb851caa5cc498147c010400d808084c508942544e4d1ce4422800d80680456206812b4e1a848d0084017c22f002428a4205cc200067186a2118817100d080a005c20e3420082a0),
    (128,4096,0x1b211ce27ca319a34ba03aa060e55fc274e1168059c121055340840285006e6816e223805a084fe04e62586129a874400ce337476e87470153a2462229c03de501e024030de22c841ce051e112e40dc123625320),
    (128,4096,0x976004c30ec1a6206ca4ccc393412f4307c7454abde00dc191c7c4a62cc1c167602565c0c4e00e287ca205681cc331e22f0059451d01be20428391c50bc289a0af205d63306315815dc342815a03),
    (128,8192,0x4202baf9a6980d8416da3c5e88ef046f860ee087891b4c69f605d823d2852282c2e02ef51cc801b8b15416d0236b9d2bc0070583d123905be46c0813ef0bb20ce88c6d015ec20daa10f402fa2),
    (16,8192,0x111628c30844100b4006c0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_226 : ∀ m ∈ [226], Handles 1 15618 m :=
  rows_sound (rows := [(226,0,[(128,2048,0x1068938038c763cc3504f60b3056246ed1108432403882a98403033c85d0ac31d850b307618e8a051a20181060858a47520c00194228046009e641a822e8c5f511c114401c980f286aa104e38901b5014417081984272022105400484031030a),
    (128,4096,0x3f10c86201809260ff3300842a29aa0f646a475ee14d44798451c1726785e1006452875caa5e8735c17267312102a002240e0150210f0126e413014202324a04e13a8526a654670ba635a11e641de112e1206154c5),
    (128,4096,0x1da13bd0444907b07f9ec101d0a7008cb0ea80c3d244702d5204e004c0ec31e303a2b207808fa0aeb25d318ff39261a3433fc39fb26301bb03a2212f4e275e410ecaa5c303842acd0e0128280f643900),
    (128,8192,0x207c248c590a0af89e64c662c775316f9620947222684afe73c70c6eb550ce9ae47c71ff0cc186584c0c2f9002b5009c08c60286e12e6223e292e4697805342396191842bca051c528f980e4c0d41),
    (6,8192,0x15e4301a2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_233 : ∀ m ∈ [233,238], Handles 1 15618 m :=
  rows_sound (rows := [(233,0,[(128,2048,0x4b89511b6e00228254256029827e02b9847d1128606c040052a007656c00e091a308180308239002d194a028c205c4af015f01c8c7cd48c1086008404bd89408a50188250d05400682168005881698650166020481c003b7002210400780323),
    (128,4096,0x8370114934612fa140a265054d9910560b0082a04890012138c12b104d735d30389380d028854b0008305d8156d330b079626d1217604c70372300e061512e8043d024a44d6162c0527235d010402bf124f051b3),
    (128,4096,0x2d60ae207cb09071c4b30f11b6466ac1b0663bc0c770486b5ed33f861260a4402b910f00a4e45a11c5607ac3c0236d508ac02bf1a3d06b2260e0062134753f722420716341f0896b21801ed10350),
    (127,8192,0x4bb845cd1d56011108d6032dce7a6741e08113c030487a0c5614e0023281632127316c2a469109162a2b419083c0017dad20368a901eec17d827880259b2f74801607ab47728149c04cc66bc0)]),
    (238,0,[(128,2048,0xa6e13fdd4289b3160620e409ab31561ba25dc407a85184fec82d046b985104267cfde11b41fe25ac11d8a6b1552e33d033b85de1db811443289c5204a8114471a0ab10a3842c040885d01d683e440588b911562154404904b9022811441c800f1),
    (128,2048,0x178d0eee5af11a6e9d47e38e1b74f694a5d6d8f7d5e3a2b350c1a6755dc250a44798589437efa9d040894327fe747708c0b11f22c8d327a53701362d15193923d064232864bba00b1b2a2ca46c2ab9f2),
    (128,4096,0x3df86ca8560ba238a19a5e8e85589e195e88e4f8966ac588d2fa23b94838867a3709624a4eae04c8118b57de017a1fe895d883d96f9757561432112db1279c10917c51ae3771d19571045162dd1cb1),
    (121,8192,0x71b124a90b351f7a3365450f8aed5e64289bf4154bca345176c2f3124d8938d80a305c348b6bbdec008a21c5051cba1a508522d0378ada24840d32434552238bef45e1e8cdf4)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_253 : ∀ m ∈ [253,254], Handles 1 15618 m :=
  rows_sound (rows := [(253,0,[(128,2048,0xa9a657d9490c1194a44bc8a15f8666bca0a5b09931e91e564b31625e2ccdf8fc61b83fd2e8ff620a9f0af82e1489807d86699db2224a4747f8bc1fe0a0ca1116f27e76582d1834324a63c0c998d62188bc9e23f260408cc54d0d060bce0ad04d382b1fe0a89784c90bc4bc21b8273),
    (128,4096,0x15e10e0e16415f99bc6ca62de33601fedc5842f01b26704a77e6e4d8772ccec6da620f7208cee9c4140a3c25c49664ea188419e24d2651d74c50312e18139951e9a5f024708687faa78ff4186130340684173049542434c98),
    (128,4096,0x29b8f238f6a19bb8b8da4afd34ccfd24aff231ca599c19eea12fb9869d03aed39e596e018d85655bad5206fc6d4c79b6f51830dd1285a03b4996ca3499d49cd1c3a8b5afb3e51d863435eb87c363e15e192b15f),
    (106,8192,0x8fcb531cdde4d1661fe103a7c59bcf586da57c4b2ab1d87700b99492203fd06aab9730231ef54f920159550c2b91470220c0afa6d497963320ae7bd8d43fc5963fdd1ee313c)]),
    (254,0,[(128,1024,0x2b214407b6e3c81b598c45d0b5c27709145af41d41f710c419902550fd085446b01accfb1695a19399ca83047c12b103d50118954bd036e157311cd93131ec7b629c42751440bb11accbd0094897123cc25112c817003c0270),
    (128,4096,0x59131a1031915f9076936e1052d41fb30d32563031b287f237138c700cb12e763f5378712b93175473b013d151302e11007138d218f5375226d019d01551059561f11c5613f00270035811901c91251131910d91),
    (128,4096,0x74540d3109380bd05f34f150e95226720ef1155190504eb10234039318994410131301758d3022d44653789914b055f25970c5b18252899181d14fb27c75b2f1c532aa330170039094310853a130),
    (105,8192,0x669015a98ddcc4ae00a7100b987ac14ae624d103b8298407662ed10455888dcc78280fb1201a838c0e8a053d54ad91c642342233331d3ba834021e072d1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_266 : ∀ m ∈ [266,273], Handles 1 15618 m :=
  rows_sound (rows := [(266,0,[(128,1024,0xba260007a453065c0c9034e001836621d813a1088050266023601409aa0ba014c1d281e40b5827c05980f40129058127009025701aa06291cc26b00d6163849200d80c601a045602e004800b00220110004216080600b84060),
    (128,4096,0x3e4047a00ae06e829324458173e04fc04c807020128001411aa043c11fe03e4047e019e08fe72a200ce48801606076800c203b2030a1598156215ea012c00b800ae01100572126c13d8223204c8002c038424b60),
    (128,8192,0x17a80e34100001d02207845680dd8000408410044c4ae4b13709c1852a0266e13e3381201c4c2a86519201ee90168060600c20b6508d34239a06aa091e101c4867a15ee02b3818d84bdc01c309a4806c0a6920),
    (94,8192,0x135810e44605109280f3c4760299d0ab3042c823b0071309cb8550c072e18f9014e000880626040e29d7000ac000804d9119a84e302ed42)]),
    (273,0,[(128,2048,0x1741130920784bcac2c81c2b8d89e8875150adbf8124ca3244a38a8a8406ad7d19f10d121b64a8048b52451066a3910e9c03350cc409c899520613bb63cc4a3590a12a4a1514760830116c4032013a854207e226442e081b20728079412083f1),
    (128,4096,0x19c4879541aee906207116c45fca95e442251b6960cc865f51909e0d10d2803884c489095ab88fae98a7c0996123389fc098590d50a9b2b71aae3203592680aad8830207811ba28f11256918a91f02a21c720e944832),
    (128,4096,0x1c9c23043e6a8f7d7d2043f256b1c6185e39f11522ceb92f12f31aa7e51a194ce49dda23aa1128738ccfce8a8ee8df296be93fcb68c29151326aa1aee103f1a8f4b881bcd5024138c198a2843d5b546dd1),
    (88,8192,0xaa69a95ab2e11bc10f01251cb90c89024c1491c43150c369329805391b790cbba90c15b4a396c83eb4b3a25e223db04b3960124)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_274 : ∀ m ∈ [274,310], Handles 1 15618 m :=
  rows_sound (rows := [(274,0,[(128,2048,0x7f05c80a544170288946e085c422020d84d424304150096186f08363770275203108a800b447e043f224c122808a054608f44018258807510de401861388210866315422400a308ba015880d0442084880d8a01802d081210546048c2440244),
    (128,4096,0x192122e1108a11211ec32d02204a1f28858a70a13ea19cc6402136a495a308e106094aa72400576a24665f4002a342c0632a0a8131e12781156029e40ea113411c04646412033da433041d2a34243d4155830c84),
    (128,4096,0x2487200fc034d401e2192a4ed08b3413e6156c16c0176e1e9a370a1084412cd60a14c21af0720641304d44c5104300413e4188477210f60abc576e1c5875d60ad2780405f24500a6ca127652b83),
    (87,8192,0x168830fca3cd50e784f603002658502689133023ba0444209d88f8869cc4081fa117510f01620059011c21563549188f10c8523184)]),
    (310,0,[(128,2048,0x16d5098a45fa1fe81ecc61d567157653764ce8c17d77f43d503ea18b16d745de83e891314062e24518834b607ee1bd07fc83f13666566410b81b21c227748d488515126646c4a09083a096640e843d0bd01c26145c07e85fa096208c40a80152),
    (128,4096,0x148c604bd11c05cd345d10c8b458c5a8133a389a15aba0f8ae992c89bc3ba0e92e68180d0dcc9999ef4bd18bb87f518f7407b72b5711d615d41ad72490297114f110b1727723716a1d4a1039f21ad737530a310f36),
    (128,4096,0x8fb418f4663337f184907ab104527eafefe834b4643e364c9fcb37c5f1e88dc4134b7ed5a60ebe2e9d2ccadc8d9bba418f1ba3a6acc6a0fd915ac46d8cff90e1be0181e993f8d904cb3be560251a691273c),
    (59,8192,0xa062d01760ba3b4d21c671f188adb24fc96aa8a2f73beb89e451a6437533d6e9a7c100e0e3de)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_330 : ∀ m ∈ [330,342,345], Handles 1 15618 m :=
  rows_sound (rows := [(330,0,[(128,2048,0x399c7f0c700064926c0e78025140c24c06c28a77122c02cc6a8886400d080804f281f100082190038002219a6634d823887a117c343d05180f1197c017d0020c6b488c30640578c5630a4911d02e0870008c30444100822183a30bc011081900289),
    (128,4096,0x118204488d909b0a07c0919809398b8091d8a4d00598eb480d28eae01298c50205a8883806a005b2520881781e2acf58cc68201b9a900cc8bfa5300f8134d034340e6199111f1dce08e80cab1cc85a8b118350e959e6),
    (128,8192,0x27428c66101313606c1c35cf00d60c7c5b0c28c0082057b1339a1d8c67fc243011730a79e689edccd4201431253016284a1004d3183d017c0cd18215a12e180f418a4222b01225a085ccce224a311d480b3cc4fa0),
    (45,8192,0x136a843d32128966cc484241b143a824b909ec883e34930931812ec0)]),
    (342,3,[(9,64,0x3505c0d08c170)]),
    (345,0,[(128,2048,0x17228891b99671060fad1e11084e104efa3e072c247c6921a1234c23494ed08cf12daafbc8ce921e170c240482ea8b18126eb0c89190c0145087d142fa823414820ca815217f2234e5ac877a063104083c2c08d84280e853c46907a105480a841f90292),
    (128,4096,0x31451604b709f04544156ba980b6e72c4dc88fc68f91e394201d9f69b2c510450ad1a9dc4106769e5ac9311600ce7bdf92b973738c46a29421bba19ac006118929ec13f31d23a2b1d152ae542e408651d3114c206e4),
    (128,8192,0x3591cdaeb01041122c0050d9f4390241b4022482e84e8a754d099a560f2238411f021eaae03a22baa55da1209074e2129774e91ba543e82daf70f122e58890ca993714caa7e04504e8425047d05b5460c2c3ea),
    (35,8192,0x154822a52973bb2525fc33444607107c9dda08f184)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_346 : ∀ m ∈ [346,357], Handles 1 15618 m :=
  rows_sound (rows := [(346,0,[(128,2048,0x6621198904865d16f18069d9da1329c11608a8055a0a8418582409544218c11200c194900a50439c09f10751144023026301446908128803019080902419825a088418ac71b023904480024a07081f9838084811440171010084e406ca06000620181),
    (128,4096,0x53610f65a449808ea17b27ad42b3a53f08084b054b8564b461a8a19bc1518429424aa09c0477411dc4084162a86cc7900038461de15a621741406708411c8a216620ca4c291f215a070d413dc1678426a5052116e4),
    (128,4096,0x11542f300274896424c020b555b099c8e5887d8420602f244c78ab849dd09674011452b41650a5f43bd5b5786fe09718902067f9ba1cde9c34e992b43fc5d0c9a887a482054433f17f4901666767012463),
    (35,8192,0xd4a723d2a1f0e37043d55c8670108428a105414f0f8e)]),
    (357,0,[(128,2048,0xc408c584f835cc948540ad20293e11368abb838a92308a213d121928b484ee2bd2a41a45035eaa10e23704aca8f659b0120300a44420a6d1288450ececa02c20be424089708c641d36068440202a110e67c508847108a418e02d105f23e04a81f10272),
    (128,4096,0x392d376216aadcb0aff90161460d85e0b4f2c81a059aa1114f887160f429f10a111e9587b1618555d110e254812d6b94a17f450834174110188b1267b23d5450da27f243b4029177623454333844623d4228144bf2),
    (128,4096,0x1f6e9ad0549353662eeea71aa56a2c782988a70c42c54dba487487ab73364aec3fc309ea48c847ca88979c44e09815095c8fdef0f740eca270627998adf12be10faa11410df5b7b20d5087a96f5be2c631),
    (28,8192,0x171ca164a3aa18341127841a3a8792)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_358 : ∀ m ∈ [358,361,382], Handles 1 15618 m :=
  rows_sound (rows := [(358,0,[(128,2048,0x14045c5d2e74242360c41fd1e3066f481ce38a4a7104751dc257888db02b008d09dd123351b41ae8289a17405a22f581ca08d24c3666cc0181e1125f418cd78ab8342427ec0a894701fe60adc21b8cb421e232580a988123e0ccc0a906339e04c40d800f0),
    (128,4096,0x2e093f08db7cb120b27e37e4f6fa6d7518270db31f622e6e7a2ed1a1216813267e09444468c255b3e99fc9f821a18cb88593f777138708b5100f48f3126d3653168d005da7db13ef452d44c5337341c5400f0051141744bb1),
    (128,8192,0xe0f10dfd4dc4995220e1a17dd22d4630e80f914d2b943506a65bde7e4de980fe88abd12aa5bdbba674720aa8b24512c63fe02e4bd836231b4574a85965952e147702ea2f35897e621f27e9c339e67b1142c9155d9da25e11),
    (28,8192,0x27def4b127ea971907a0f9c4a874b19d)]),
    (361,19,[(61,1024,0x4701ad2da22824bdfd99a417204ce8a564f24cec06186803a08fd515991b815401230f4831303584f416142f0101825a)]),
    (382,0,[(128,2048,0x255a8074acc6358d854442836c5a593f64e0f9c499d48540ae44ee90e897760f23104cecd311429a033c15aa0a54666283453393f0a2642c02e8ff20e4fc7398411312428d0af98e7d036402440a98f5109fa326055b83940a2c10d013986f21e0ec40e880b1),
    (128,4096,0x16f2f4a6b9eaf9fe023e8576331a754e16ce22465486f782d4968612a57663962cf625164bc8dc0204d13487a5dbbd6a9e3a16089a5b810a2aaa3a5a8f1ab4345232162c94819459f12970541135166ed433334a711352),
    (128,8192,0x1c9f58f7234b27e80706bb93f263a2c951f023053d3f5bb6249fc64520c6270b42dab130c462ad13d012aa249c220241fbc6dc93dd4146220a742e0b8ad642fa6c8b731688386400640db8409ab815c8826c3f2be615a),
    (15,4096,0x51b8ce48d6e96f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_385 : ∀ m ∈ [385,397], Handles 1 15618 m :=
  rows_sound (rows := [(385,0,[(128,2048,0x1b8843733825a3b264cab58b6833e681c069b4add29f20d98c33eb321e67c156bb297350d4458d2988d492a264ab1286064a0c069f48848993320a62987fa264176c724c1719518314864cc69986441a66244417107f80ce6198c33983d304120707f8076),
    (128,4096,0x8896b03644dc08c9859960368dd66288b2056ffc0e51fe8363fe5db5c14ec2ca3b1625603d8df94d378916998f4e26cd0f05b29552190fd18e911fa8fd47f9f361af21132b8f4b4f326a1a9188b4a971c982111c19f598c),
    (128,8192,0x1de19bf32d1225c10ff2071b3e8a2be7210432a9a89151c06a27580310f7b6a4331176d822f52b40a05c8cfe6b4a9253486290f3f0d82c0110baa1947c6ecb206998c7ca7b1904602a0c26689106c0cfe121f929e4ee9),
    (13,4096,0xe9262052)]),
    (397,0,[(128,2048,0xda616132c83e532ea013de9641751a76ef8b22e0ff31c05698b3814c32372eb9a3da19b05b5810014195f5ba0a92cd128c105580970c9b3a6031e644041020b93e4c5e809cc843909603df0ab800e3237408803820163116024480430760016012c7f8161),
    (128,4096,0x701add8efedc43ec2f4d5c648925504d4ec29887fcdf0145b1b0d04c855899ec00c815011ab8dcb18183829ab1bdb3a0045b61191a94847e005212f31e017810d302ba02fac2a7d370c07326b201500106c07c02623),
    (128,8192,0x15a20775084c005f8c58ae46393b7daa344dcaa1e004044829cdfc83fcce027d105781b4d07f93f003ec7fcc566fd125466665d818ce80bbe0fe523311b3eb19e20f0710869832304f40b0b900e001f08f9eec1418c5320),
    (7,512,0x1870)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_410 : ∀ m ∈ [410,433], Handles 1 15618 m :=
  rows_sound (rows := [(410,0,[(128,2048,0x6a2232063d947e60e865a896c8887017a39fc72e8ce311f22a1406c8a5f2320342041f881f09ac7564049888700d2543c2760c5f0130057c44d042d499a030443e84d61904411802804111104405001f887b004c2075a269c0910442de14041908280),
    (128,4096,0x43e08fc51a43a3c137a85ca8b1e2aaa368832702280169001900450016a255063a809122366313413ac11762202063c001a25f0003240dc052621863040761c43b8367c11181292158c9514824a417a307e22f61),
    (128,8192,0x5328c03052641087043a34898282e226203320e4e84e2e01a712d60a4aceffa81000b6380ff120c2574b704688f3caecc141f0ad8894a4493a111820a484104070e20a54a428818c4bb4034f281609a880e801),
    (1,1,0x0)]),
    (433,0,[(128,2048,0x3504315a1003d972c617b8316184914a660ad14028c801026e58288b442044043f0c228295132c0b00cb600a435cc68800ce82f85588cb4403c009401a86524c5980f74284442809818d6000221a0c5180e100dc60e80494825609e007401418306),
    (128,4096,0xa150d036a8494f6cc0446d916cd4091703d0a2c05170c88113534bf027448e1097b9a2b0a09357201b103a9786e43390a663535511805b5034070f0049734ba067b07fc288337de0238b3eb0216070953cd00553),
    (118,8192,0xf1314966ff391191897d8dbc0f850981c80b9a300602706430280585e4081d34419be20079470709561834b8205c6cab06d139b4009e065593327992100cb666fd0015885e80bde610c0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_437 : ∀ m ∈ [437,454], Handles 1 15618 m :=
  rows_sound (rows := [(437,0,[(128,2048,0x8c62318505894b166843f8e70935f63b2330c9629403113e7094655381d3560a0c4924925738244fd8cb78951221829d050d0aaa14502af8c2c091b12cc28ec402120b109a238841690ee108043a548609061006218483c1861201e405842708042),
    (128,4096,0x3f932501baa1b9a28477d6c451e32583175189f1500287e3b3746e8505b150d13b2105b16af10912a51412b336d215d248f13df48d825ca805210d4143d203128f4146c223e259214c55014a21e11ff123611f42),
    (117,8192,0x2d8cc8746ee541d78cd50522c2eaa543488e88db228410223a8c3248e2a241740970a880dcf82ca1107233c9855e04cfc352a12b9d42cc841315dd19f1c4ba248ae60eb18e048bbc2a831)]),
    (454,0,[(128,2048,0x52e01d4dd98ca719d27335c678b27158ee1ecc628d67aa9e2c54d638a7d12368b9546481bb10de89c4405a04d1652829410eb9b11572e78d9258953134e82dc407d09f316200558048099411344e4496a07b10f6203dc558051106e808441388031),
    (128,4096,0x5fd1ad5d56d021778c74ad1a67b50e108a315917c2d35dda203719d13df49414257460342af823d19c920b141f5e17d00cd73e1179b22c7618304dd057f14f3d2bb4327102116b115d302c547232429c0e744b36),
    (109,8192,0x47ea360c5812882b14248a32d094251d360ad88a2c5332032710fda01451b72673b12d2a080447d684bf2604a12050d6226e1a7b789304430620e91427b264d0a56e8c91)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_457 : ∀ m ∈ [457,473], Handles 1 15618 m :=
  rows_sound (rows := [(457,0,[(128,2048,0x97c4669eff981ccab81010ff4ec6380c331cdc3200ca54222b0a0047c6305541899f24e8040d47f81fc673c08821c3304200ed26a0941317a943403e40cc999fd3c20670cf85004034b232a4900ff15880380468ff08062d00399849b06e607000e201c5),
    (128,4096,0x276464ccca86425db2ce4380e08ca7c3b8bde00e66e1a85ea30bda96105c9110b82e8322218bfcdc6028c014ab1669ca780a42ca4938d032a63c51a768396305580b483a753189a529bf70d383902bf063f30cc059b3),
    (108,8192,0xb3663df92bb840319eb991627855f2de80a584bd38ec873075ce2944622a63e122cd93c03880d601f2e2256e02ad40c81d54661736ee995a41c02629c01f5a2ad01b86c8010)]),
    (473,0,[(128,2048,0xea8369d3111064777e6f184e12a9c19ba69a5943e3f1207dd424d5b948539ca8a6e00ea8f262b267bc9eb8854865a828880d0b19106027ed8e7102733fa614c46f116f11e4e16b41c8833629622f9473a8b950f4c2bc80b88204076604c80990273),
    (128,4096,0x9923e8f7d4515a1532665412a5363db3c5c2c471d3435de3caf160b392540188c82109717ac36551551192438acc4f9184b944777a526f5531919947141138d3069a92012b343f727c6503f902020c9e23f821e8),
    (102,8192,0x73c420da3c7d11cc231913771440c8f94695a3544943d49fc3a89a3e675c26541a11c99c3120771d789a598a804273736f0b92916aa2f07201a10e545618c3bd6)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_498 : ∀ m ∈ [498,501], Handles 1 15618 m :=
  rows_sound (rows := [(498,0,[(128,2048,0x9a466d08f14b0e97fc461394601ea043074b1a2f0ff4d06d180be42de6459045a5fc1c3028f083d6701e4219003e01dc11f6c84642ca3426633c857c5f291cc2d966214af00c4b0e8c428888002022bca0e0c50408000a06380820185200104130c0e00140),
    (128,4096,0x4df304a11eb14fb8637ee0206056c58500c3423b823e848722cc2e010a1240447dd4a1ce8d7bd91bc104c9289a2a0b42b919f731d202d71b8004eb296a5d2410b50212286e2a56333d2b8f127711f85c80582590825a054a3),
    (93,8192,0x5020658ae1a02bf427081601023e31881c181456c4a1038e011fd2c5806d30315d4be931bdcc76427c618f2b3025a146bd28d49236484315f1109ce3)]),
    (501,0,[(128,2048,0x231f64262c72a0bb42a6c2158a4c164a486e37055cc0ba7171aaca84748980449c30c482808fe16ea47804073a0c4126a4c48528a8843ea498095ba161229e23b042590c927e078461109510dee4c882a102911de4115037884a8010a06902508332),
    (128,4096,0x14ea37c26e52069143d90bf903d21b6201b10ea7226265ebc6e39c62e60130d117c956388f00c1b19f1d6189c1599764d58df17d413a811d1193552272065214d12b84393113e21f2271d25b84011118b422a83441),
    (92,8192,0x2b16154d013d147f90174880a83c5177a380b4470843e3e62b451017a02289d2e234b2209b8e6c52a281e823a48c05dced424b51364dc2c84a6c841c2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_505 : ∀ m ∈ [505,518,522], Handles 1 15618 m :=
  rows_sound (rows := [(505,0,[(128,2048,0x724704993c4162b0fa0d960c888fa89634a3fd1912f80ca1a40221a080464739c290384725e03c22c181804f0c754194128cd24407e002392f4de6c4185c805904c42110c7501275418c1f0081b103013b031d820810401b2c13c04b306a30bc001002a30173),
    (128,4096,0x5f004844bde9f133d58b71611f8a4480e20c70bd50676065b807f306d06fd455f05051ff76405fc4d6e01e814a9329328980f7548c123f20dc0043c608202f04bc6f00f640400d41563ec01187fa6900638168a8f13b00173),
    (90,8192,0x3c4a836201c302b20ed3070e8ff0db83e7793fb31e905cab49620a62082007ce93b4823c0e8a1060c8c60d537c3fc2b206af20c5822487f8b3c05d2a00a0)]),
    (518,0,[(128,2048,0x1361d844a996d3429a45745c485a30522b85d87e81176b26049d94094eb649604645a1847b002282ae08c8be727d6ed5c017a30f02eea1448d9a96b523a076502e90b9140ec22503688fd0132034c472911960e6238d005888120e6814600680050),
    (128,4096,0xb5525b178ed125509cb51510ac3455324c313e30d751aeb0b1d16e508d32b65407d11f3b3e36277123d529f699f08312779048719ff84814343067744d310752901490f22758685169546e5138900c714cb05212),
    (86,8192,0xecc8d2231fd07e0a81b48646099185dcb123c222a0fbb074bab6bd019a0cff003a8170481162ba1436b891c54c92255b86b4a2a74201607f92)]),
    (522,3,[(7,64,0x38370345)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_526 : ∀ m ∈ [526,538,541], Handles 1 15618 m :=
  rows_sound (rows := [(526,0,[(128,2048,0x15c887f13b694364fa891d74924ad6c0b8bdb7a8e43cf4857f1fe175118a23916923134ca0ca8ba586296c434b25500b68a7e8109ae312c6e2ad01589a1536e222445e89bf140e800c484a057307a223485e806f30f680fd04ab83f508e803441c900b1),
    (128,4096,0x155af2022aa6e86a84866966cba6a55243d1347f9988a658a2abb49b08be5dd9a9b9199a297a5e1d48d9903a46980d88ab6c1ae8d41ac2191e9d091d25cc23bb38589358b0acb16992791f43d769f227fa729364310e16),
    (83,8192,0x35d1007d9df406f3466314ae9d0f50327a147596791f4519b7c71104db902dd0636e483213ba375c179243c346e8d331189418dc28e2e5b7)]),
    (538,0,[(128,2048,0x1a67ea4391844d0c6824f98571c4e40d8352828b891d28547ad455d8a7cf2130887d916220b878c82360ddf5330718c4da8488205c434c8ce04844240201881980ba10b410e5a588467080c7168016805718921034e29845520367020206840208284),
    (128,4096,0x5430de808ee0ef20bde2720039e398310fc1e0cb614aa20b40d3e21e8e02c382ce84fdab863405939c7e195990ad0cf87223ed21ef53750b636c32006c1b1d0d050bba00340923747d149829fb1c316a1c037c0c230ff27a1),
    (80,8192,0xac82384300e13c613f1830a4a8d69c2d3a155b04311d44c898a44e303f79442cc2d0093c11b7a863c01b8445309fda924967f421f0142)]),
    (541,0,[(128,2048,0x347318c3c740778c1f0448253e63e28892779c32cf0c4e8352157814b0e6c095a24b6c3a002a98a405406a580f4603533240a3c039a05261be4bca1000902c8c9c8ca880e9318862e005db94c00322460434802b91ea61e001d108f30ea001c02218159),
    (128,4096,0x3a1c02cb99118df1c86a63388fb3e32f719a4071304768207884ed10283e96381817f8ff77634e168e0011c075120b3365b0a0130cd53ea08bf06ac318d039712f005110325334c64b833d06659003401bd523f02fe8),
    (79,8192,0x49301a0661bf0909182a0c7c523253525c1e4415080d9928f48425597c403d31455206dcc15c01a491cf83c707f97200b00c2d90)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_561 : ∀ m ∈ [561,562,578,597], Handles 1 15618 m :=
  rows_sound (rows := [(561,0,[(128,2048,0x1268de898308e67b9885d88298dd8250a54a10040bb34082e5a05360982430a339506188f046e545348fa894925f228e44e8905944a8445c4b088f5529822e4501a072118620b1c18382d4240403c43eb86e40122218854103b103c20cd421100b4),
    (128,4096,0x38628ed1dce2a5f1c24473b25ee48de1dbb14204d611101499827191c1111162ab224051266710a2645473845f0108f55ff440d5aa67a3b1b4819a48108768c704b41ec82d312f6288aa28d789944ac21fb77351),
    (73,8192,0x1f94811a85421a3e0b7d293a4211f7532ab5c50e764e3d16c610c3950002b6178fb891a844f82c6c14d9884a49dbc491a1)]),
    (562,0,[(128,2048,0x1b047c87c8052327263d3925a079539a4ab1029d8c6611f87c34f11921a94133443ce40a8804984f90409209014648d98c7e002430c486404c913f15ce4f042e21ce2420a588c5a096a2de6180cf182a424084f807250e427e1ba83940785038819801b30344),
    (128,4096,0x3f012f8e27eae46c0922ea426a2fc19ca151c2548a15033eaa9c81df4a6b8a1e6600e139a7c4e05f019ea2de6844bd229e4c85c9993b123685dd08309dcc829a84c584fc29b59208919fa5d580fc0b78620aee210208360ff),
    (72,8192,0x32489fd16147d413f2642b10f3cb38fa919bcea269021593129608298468b43acd08fab029ef8e4a4a2e212d029734242c5)]),
    (578,17,[(43,512,0x3306e91a09301421700358b0256904f824429c33121184d842a01108a883d03a7)]),
    (597,0,[(128,2048,0x35b96ae88f89b0d0d9955111724bfc59b1474a60b4c5e90795421bfa80b629e39a61462b20d50488a5d857cb585258acc12f249b446790f46c4fcee22a85414803c8d1921f127ca0e48b5107e41e623c84a820dd51c040d9c0b888d1088a0f842290142),
    (128,4096,0xdf545e81f99b91145f075e82e121c7714254aaf8ab011857a88108c787f2b8a74d91cb3105f50f2119529bf7431122a24045ab3262353dea19da7c4486a504a783c18371a1a56b6b1c1730ca20d20f0586626875),
    (63,8192,0x1ede81be4479d4c591ea8ef0be06614b2d65e4e020e0a4a983c5f024f8124a168f54423a45ac2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_598 : ∀ m ∈ [598,614,645], Handles 1 15618 m :=
  rows_sound (rows := [(598,0,[(128,2048,0x27127e98c87f6d7bca215c9fefb27eb0509399fd1a1565e758cb925e41d0199ca511e220a45b0a2af076ec85c406a173107e07044bfa0c912a643d1bbb3512e6224455ba01ba1dae8c44e2c8bd21f26fc6390f2d64234433d06b70ea812d813889110662146007b0032),
    (128,4096,0xc424be8d53f0e104487f668a3592b68843859cd387a6ffa2898d62d6caa5dda834b4cc83fd84cfa0a098bbb5f88109e0888388e8f78d4b8951b40f8802a4d888dd96f83d612f97ab74ef048fa56d603311fb568133557),
    (62,8192,0x6ba1f6b1c9c502790e988ea8b735153e31af21bd8adc7513ac357a700d222dc85243d01a24417)]),
    (614,0,[(128,2048,0x23696ac43b83fd34f205f42ae8e1f349eadbc0d182eb019a210c60380810772937c26b80e701de20bc50aa0fb060a296c0b09893269e289c08e8013257e284406fa1e1036e8164437903510be410d05e80ad302a013c41bb88d000e217402290134),
    (128,4096,0x8170fd912693a6f1f810071169719452c8b0347084707e13e0b21931e631713069146e94ae50d4d280913b90b6902034125214b396103cb52852b6f2551046300df00bd066f03d712010793442f00a52149056b4),
    (58,8192,0x3e903c1a9fd425caa43779df922a4cf1e44a909468237447860d0934c1b9884072a27c31)]),
    (645,0,[(128,2048,0x20045f24ae1ce216e4448c5c89c3188c656eef4e5cebc16b51b4b916a111033711a42e50880a3a51bc430096ca02f14f02d144dc90e316948a8c4ba20f952d640f101010b1b18a40a8457089840424471446a8fc10e4217101b201b7022e0a900608112),
    (128,4096,0x3aa2617508a240d1438aa4f107523771d3a2f6f7dec10de220025db1e97170a416e514c4c78421e16b976ec261a11654978133b49b4a3591276a1f410f5519e53172a2f73a522b2595d4168122d43cc229116bc1),
    (50,8192,0x1b8a28c744922c59115ae23ce13c1bc87a8c888b151008a3998a7a8f5d404914b7)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_658 : ∀ m ∈ [658,665,681,702], Handles 1 15618 m :=
  rows_sound (rows := [(658,0,[(128,4096,0x180142019f37c42101feecc43c52859b84183428046c004508783030c609860a9112f20211e4148c21e03021d4221073c1b100b0878763959219e10a5085a0074381829a33980007508f838db209c2036205510f09210b401aa11607132b0ae10ae10aec06c20181090803c400c401810122),
    (128,4096,0xff67fcc25ffc4371c9c29aac857c96020107f9d93f7d6dfa08ea296b380c0b9426e76e8022d30e1e25910687258b169a0cf85ad62c5021c63ce9600910f013f9ac747814be133e148cd92441027180c91e116416ea113ad),
    (47,8192,0xbb269d50cc9923dc076e725544d6109ec22c0158722070546c43cb64121e9)]),
    (665,0,[(128,2048,0x384514ece6d63b24df13432d00a55896510c30af8c66a5cc123e4b60a86207626baa87c86b8a9f28422eb89292b71234820884e9b24757164a3057aa052120625004bc918d13e0479c80b08022122244043088bb11a4a161424106b303a218440310072),
    (128,4096,0x621674a00391d830c408d0a3f820d20c790cd916a1a8e2117890060b96186bd0d90e8f88761a6a8d7b288f429b29e89e43152b8d1516f0a2116348ac123e55753557938f388230515598294924ee323c11e724301),
    (46,8192,0x76e48b7ab795038c298b502424b3c630e536c439e98cd56446503f1)]),
    (681,0,[(128,4096,0xdd88d827af564e4104143a73f8425d4129526123aa12f711828654447f214320e41519104eb3654042728a12464197214941d71261505d1293116a50d81063104112ba81b92083707741c821fdb1cd513e80c84176407210d120ce70a410961098500e1054201410051),
    (128,4096,0x5615779468610d5731e21b079b619ea43e48a731b4f1ec0838314a1466525bd16bc42e4574a248e1887287f1a1d191d718e43e4792941bc436c40bf171022f115e286f92a711015197724ec18e8469f14a021b24),
    (42,8192,0x2578c495041285c745b142fe412044dc881d0804843154)]),
    (702,3,[(6,128,0xd237c0788f1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_730 : ∀ m ∈ [730,737,742], Handles 1 15618 m :=
  rows_sound (rows := [(730,0,[(128,2048,0x6488b4037f097a76909470aa638f6412c8469ea3042c72ac616a44b04b035344ff263a524875e8ebb91ec28f6a2f4e0e1d8f407811a4cc305681cf3a82c30cb7213202f4e1089fa044189434842d2986302882889784860ece180822089e700c404841720021),
    (128,8192,0x6ea104b01912a418c6a870443a7da051c44c213841a23a48842ca011443a71a02302714b34208790b789621848607ea31a69772c590eb82a23a180b9c708c12021d42abcb029424a2706e210590944e5f0435728b42099c209c7),
    (32,8192,0x14f014110d460d5ccd11c0136509a12580322aa)]),
    (737,0,[(128,4096,0x44786f267ad38253764642c168030f530156050240c1130227d70c414da25e621b11212213f71a933637443110610405050206c4065e19e23c1125d20ca11b02070103510f15081318f3002211b119e203d108e403e30c96045305640c11050302320503023300110131),
    (128,8192,0x16228909bbbc4c86212442929c4e04a94e42a44eb2a7084146a32e521fa0fe85d0827d811849bba846b4c48d23028903048d621cf4297090f4d3d0242925e5a212f51287c4de64761319b884a503f243711088a0fc9446e62802),
    (31,8192,0x60a389cc88d58b3038f0b4c41624622b42)]),
    (742,0,[(128,4096,0x10c681228abe840e2e52ab0ae29e21fe298a23f6a342ac660cd2207389da2a3689bb0af6807623bae3ba046686ae22b32036a66e879e85e6203e2272e13ee16ba1862257a4b6a1daa37a43c54c466487885f052889a88bab85ba825804fb02a8835b82ba80ba029b81e9cf0090),
    (128,8192,0x41c487a56c489a4bd7fa4bd82e2bebd3f1e08af4b2e2ed3680e99f397940ed151a2b6d51a293f4428a7240f66222bd1eab07f5d543a687d0318b4154c02856121038af55c91e426d39ea6f1445a05ad54ea831b21e92d134c91f444816a6014),
    (30,8192,0xedeea65d821a180dc48643dfc27bdc6eeb774)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_762 : ∀ m ∈ [762,782,798], Handles 1 15618 m :=
  rows_sound (rows := [(762,0,[(128,2048,0xdd4d7260dcb5519cc1f1091b408681931cf037acac100c22b5c0a9510602d7111e26c801a2db4003e08c0c23815a0272283c6cfa1b8327a36406a42d6c2ab41fe89007141e8017168994021010220865f806a48e821a8420001618080034605000210082),
    (128,4096,0x34c15c203e807e5132600f219670580101f02e4326314af2bb002ef71556019053f1a7211b11ec105f0002c04e70628013112f2ea3a4c3466610080580b360ad62980015a8b806656508c61ae07e8294c028461065),
    (26,8192,0x1748d3f404ab5c7c8c0296ad83)]),
    (782,0,[(128,4096,0x92754df27811357064d07e512d301f5375d0779229f20a533e543a5547b22bf0623140d05ad0297258d13e3019d010f11c3320f0029135d218901ff10651167118d0031111f514f020f40311149103d71ab50714081810700d50099203330791009303f005d0033202d0),
    (128,8192,0x172051b03b08b9740d324c1331838bb2d085a2473131ccb47401de6b5f27a29c08cca7e8d8126a6834c4054e2541154f8b6dc88c225eb0465881bcc30220f703f28879c022ecbef000588824814a603d61ffa84a40c1f07cf7),
    (22,4096,0xf570af70b390e2f137f4)]),
    (798,0,[(128,2048,0x78d5f6a0cd486e945586ee15042d8a8fd0a2e029c1e2810100164cf49cd85d757fac03421ce1790ad2c34d9d4ac31029ea0354518269012f8b74087b24122ce43340518113026e4374886d89b022a429c06ec1010052c26c00ee011205e007582080290),
    (128,8192,0x1ffa002526b4ac2ec1ec249ef08b48415595b20a73069681c65508201752818c019c08e6c473257391815923a025f242f8131c8b02cccd024b8207402f70cbfc21c927f497da085f011992af6ca36037300e99278c87ba4359c),
    (19,8192,0x1ce8443c0aae47c30)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_826 : ∀ m ∈ [826,829,841,857], Handles 1 15618 m :=
  rows_sound (rows := [(826,0,[(128,2048,0x4324538359849520b218f0923911a411451c843e2d3afe21e51002c0d34662480934e43aec11bc09f15001cf138e28845d0a1645284f6104b0832721c27b190b007204682228e78ce128802414ac08327109a45142520e4c0402091445304e1080218100208185),
    (128,8192,0x3ea22e5087982b22c2776aa6104a4322410b72149887ac5ae1f08abc47340ab90878cc09f89790535c854430c0a4f00521aada66f6295f2585043c89c243805ac13f2dd092f04290293c031228cc04814802c407b00d71cc3c53c028e3b48),
    (15,8192,0x1218a1c428be6)]),
    (829,0,[(128,4096,0x2a13614c8ad05ce617908f068fb1451381c61ed924431ba0226128300f7443c90f132e031e704fa600b001023d102ec207d316503a002cf921e304c1205007e031f105631f602d130dc2097001861d301ae10c7304e00e060a670b70085204730a20007005b804610140),
    (128,8192,0x27d00aa231b2104be499284c912d218d848cae0a623685042a25d846052053f31ab00388c3cd608c9b2bc06a6037670ea1a65000f2659e33468310009b0439a0403b083c098c096d217e31240872e490e00920086b42e0056d9),
    (14,4096,0x9c709eb961e0)]),
    (841,29,[(61,1024,0x1b20b184552d5ae8e012830c078bc6063080e6263193e0b9698000c490ae4101ee038682801a0ff0c4c4d010c02530524080)]),
    (857,0,[(128,4096,0x315276e336415eb5452028613b218b415d235d811461411054410540013265513af15cd33c802f641cb00304542030d13f4100601af41b111be40ee131e0195023d512312bd007a20eb2027003421b321ab10161032007820c41108006e2007202b10300001100920230),
    (128,8192,0x1e742d78146614b9113fe6cbc560e10fd057a00c2818d88041843ba450604fa0868c05ba2a6622ba0800850180a0c1339a366c1bda46a7154f030c8cbeec7a902131875c020a061940b509b2442b0401852458039883c0040a2),
    (10,4096,0x6291c5d0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_877 : ∀ m ∈ [877,893,918,933], Handles 1 15618 m :=
  rows_sound (rows := [(877,0,[(128,4096,0x27a9a4d05169cceb8e0820225b4097a15333c32f318aa12f36900d6710805acc19766b545e41fe68807e2427e003669d40159a39220ec08e608062074a56765ac028a029e6fc8558a340418c0fe4050074cc07c7f87290aa1805004e302d187a005f684408454812000f90f016601f0),
    (128,8192,0xa30e7211bc50c11092ca337714f07431c7914a803a6784c806d19bbc436e063548d1c12cfa68a314973ef00d700c2996f79b27c175a683214c700c218b40668905363028c047a0a8151418879d05a06b3501c78103a41b80a216),
    (7,4096,0xf378aa50)]),
    (893,0,[(128,4096,0x535442f5869578110c113dbb75033b1280b208d173f246582c2414344545717302225381320837a2250140f740e104812e9233e705c114b1229104f227621e5311851911065128a323810c4109f2060105d116f211d310710fe20dc20c110846001103420335029102c1),
    (128,8192,0x1df086c937100b602812a438512d80b11893508f3a18f491200d92222c2444f0846d57e66ad2217088bbc4478293612b2182711302227d106b397c0ccc6ebd120e1a055c4e8262f954741815c8dbe45cd22cc12964c76624a91),
    (4,4096,0xa452)]),
    (918,3,[(5,128,0x14c1ba990)]),
    (933,0,[(128,4096,0x7c050885211eddb2e09331064a17bba9e888211f80652aca638102a16ea211a24b8b45e143d5078222e50e91597119112f4108041b220f9200c8261219812c410d27104d168201b1212226d51e2401a417010c610d440ce10142089405f509670604051404d403f101e1),
    (127,8192,0xfe900835c32e515429590f51bba2644e20253682622a90edd7c405c1486091a1204a89c5119790bfc614ced792581934c85285a6ff424a08bcd4594e7b65280417aa192a22db115a2129a0e1c206243d789aa887998dc89281bc5)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_946 : ∀ m ∈ [946,970,977,982], Handles 1 15618 m :=
  rows_sound (rows := [(946,0,[(128,4096,0xaf8cdb1019c872890d406cc3fcc7847691cb10b701dc11d89d741cf1a85d1c5e85010408051b87f85121f0691722d53809318e223608193802085b0875207108f30057193208cf202408d9082908492026209508ca20180ff018012c20d0100c106c00327048101ca03cc01e6),
    (125,8192,0xf642d850d7a996da346a4cb699d84d08307a15e508bf84b95c76e11e6025690d384fc622fc08fc0526067e211bf21eb05e08e1b601b918698571cc5a021f808271d110209243c308f48443849a8315069d0848d4e6821)]),
    (970,0,[(128,4096,0x300ccc09fc4c08e11c65215c20a508a2046e18ba112c51f5604b10f780a3cc1516758627ea48ed082c588c09aa50248c215dc3c03fd3514558879a7119a219c16f31e82642032a2b20036201071d4121c00627078a1ced1a4418630a0409a40e6a03ed0a260ae2012704e101210064),
    (122,8192,0xa296a22150a485c012be119335c5c0698710508081d188127868ed0b4820c0822e8c69070e28861423d846d1091d0af8f2043c8e726a26111f37f13f67208f79157da78603a21ef0e130c49c33ca622147909399d05041804)]),
    (977,0,[(128,4096,0x2f7c53bbaf48b2d925d83df8cd189609a8111b630d912380080202080fb10fa1a56d87d8a0e82ea10ff004c1ad58215998020040062c0baa238211389af80de000a18b7097a0037a1622819009890eba8c1a002901d80592038888e80268814a02c10f035001f102720260),
    (121,8192,0x1d6a061485ad59283076dd80e4cd506e212f988003dc4ac4259704c30861801086ad5184b08a35919207fe12479bab8034ecf6825bf833689d7ee85804acb088801d8073b43d3720c911be2bad527f008a4444a054c6)]),
    (982,0,[(128,4096,0x2a5c43fd04344c7f4e96602c4ca5deae968c8fe415751fee9bcc43fc069c9fafea340e86189b7e816a83093f4b3741de571411b33e1ea21ba2133271a473fc57ae22282466382220340f647c7d5863cc60dc4a4017540b4ff88be84f886db01998708865d03791f039406d1027101b2),
    (120,8192,0xc43730114e3bac15cdb2914b422f983fe425ea13530c89ff2f6ba24d15dec53dd64089435107ba1d7154781435080a2801134398bf697d25bc2fa4975111f890d5067ecb4390c1d0844406b404927e09521eb9527e7111)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_993 : ∀ m ∈ [993,1018,1042,1058,1082], Handles 1 15618 m :=
  rows_sound (rows := [(993,0,[(128,4096,0x5179239eab50b328af88afed2ecc32ba3451085a352a29e89b7916a91b723b7402840ac3a0cc17b088712f510c5d073aa36882e4062a18189c8419239dba058896ad161f11b0865a1515068901b10ca90fc50ae08e3c01b16f014205980b67041805d103010214024402c1),
    (119,8192,0x18b1de522080a71740d95629f67a61817d152d5d8c2cd72061945f04a7b4986128c111c05c728dfa141c93c2c47b1474324fd908a04ccdc51c41ff21e5c55de44d6540ad02cd5276259024b639230815022002)]),
    (1018,0,[(128,4096,0x132157812a0495a1658d04a1118436a156a6348829e45d0222e5372067cd3d836e466f245c463e8d48c15b013d2c286110a111a22e241980174226440363090118c113e50ae10ca41c24096321e412c002c10aaa096d01e00921064d02a20c600a200426012400610062),
    (116,8192,0xa7d02e904aa447d67c8ada41cf0a7300978912076c30021001c021da671209f405a710614183d12791098443d2a35e38f510048285e23ab20ba84d282a1a12a60871853888a6a134010f0ed187c80aa40a861)]),
    (1042,0,[(128,2048,0x3847129c4224141d2c5848553258221ff086f715dcb9fca3f4227b618003e787571ec62ca86ff92b22ae83170eae0dd72214453891b84512b0a45d02f60409036c11e0ca184710aa07298888887e00e4012c80a87f8881210226b41c08844054a0a8026682c4),
    (113,8192,0x33a246005c2043e42c8b88488a3a1f9e4f48eac28e5084f81729b1c2128219cf8961428c015343055945282802404a20e1008f02de2133a38c18466c05ee73c422e2155cc6900d4890178855004a989)]),
    (1058,23,[(43,1024,0x182107113824094122498c5800c920c3088414138051004104f4312006c211807001284341)]),
    (1082,0,[(128,4096,0xb2e046a06dc342a15de46c242b0465602d63628185a0802148004c6770c8118138e137803341510365220dc55501570249c619204d433bc31c8207c103402967398117241aa30c212e4128c408a2112117620f2509a1006209210b2008400465022307a500c200c000a4),
    (108,4096,0xc9ed6fa38b0124875741eea0b7c0328ecbc41c205ba8a82484a26c4939058a82cae3030081a2bb80f8618f401cc132e33aa023015165046451255a435d8101a38021bba749a243c1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_1090 : ∀ m ∈ [1090,1093,1113,1170,1177], Handles 1 15618 m :=
  rows_sound (rows := [(1090,0,[(128,4096,0x4984c3123fc34f451c0e90c41782a10e5e4f11c8654221c24e05bd3685c59073283205129dbc110e2869107388799520e710f47a73b420ee749e82bc109633de524e13901342a100a03c10581294321621e600483072c01440ee1122a0eaa04e70ba401870062064403e10021),
    (108,8192,0x9e4001604f30a63613d540120d46460b4d642013b3556053c3c1a6eaa0513a542a1a96222058510b189fb49a8af8e604423f239319d882d7a2bea50529b52581069942b874c2229414dd407dc2de0d07)]),
    (1093,0,[(128,4096,0x5d6637ccd206b4f2be807fa8d3467c8c1d257ce01a06595dc1450821416847faa6909fa84d1a7b006f8ff2bd056551a091514583108704dd32fe933b3322b3e8023303151fe3006560c0f900da3fc1e4069980344452429981b00568431cc518016d0324af8320ff04600453010b02d0),
    (107,8192,0x2a8647512f56034198cbd8796188cd867c008420ff01d026ca567e4bce606052356d02fe0d4ea30bd07d5b1b5e5ae00e1294cea289c10ac63a1003200e5f420c6b4d2be9cd539d95f336808b186dc02c03)]),
    (1113,0,[(128,4096,0xc8c591d18691c1155bc41e20af460315a7100e14320851141c6886454a0824e05aa0c6c94e848614ef286244dc8912952d69490436acd5949bc4ff848708f8540831097a28db2055104509228891a005a022088b08194091a09a08a3a07490f09250531068202c200fd0172),
    (105,8192,0x48b083a8286d1a44093c613a228de2299dcced545ca5bd2fe1d9a006086084b1c2f95200a1026e09e82a7016ee0a7a9437c27ac501f099e8558280a815f2aa7e08c4f057f15ef0870887c087352)]),
    (1170,3,[(4,128,0x260283)]),
    (1177,0,[(128,4096,0xa1a6046738332b31512637e34db4155683211872be3b063c4b0cf2e5770f79f1187d18b788413a8d08b41b1711f4291fe33fa7b52206e92d031ae0bce4be4fcf58d1b24941c3f5404cc48b091e46a2082d00b843708869024743f580dc9780e0866a86fc86e10260ff0836046302830293),
    (99,8192,0x839902264785139cc3d0c26c5fc591022968fd61e4c9dcdaed1a8b8b8103081285b627be19415526949643715e398a4d1c852f326c1314f14e8c71a60a5a2dd0c070c1683)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_1201 : ∀ m ∈ [1201,1254,1274,1318,1353], Handles 1 15618 m :=
  rows_sound (rows := [(1201,0,[(128,4096,0x15e60ad1292808ff893e0ff4115a4030d298a3c9106a067808f23fde080d0e56781f039e9248240a4d9048094b040013f0cf1a521006840700d0ab4f9400cc07600b44978a992f06f0085306ac246001960e201de31b1216f012500d76016002c6034305b0051006d2025900a0),
    (96,8192,0x40306f3da1c87fb02c1a1f124503022b5dc2336052e035a820e10bde619d04db4b688df870c0c5202401fe4f400541ab181ace00cd50de4aae801af23c7031902d64d1a204846)]),
    (1254,0,[(128,4096,0x20900b5312d019db431058d21ab022963ad310920c5211b67f908b1223b209501ed35f300efe15735fb031d31eb00f5217524d5c30731390101621d341332396109206d61df0341602b60e5303100a10101003531f9217f011900b5304f007f30b500230031001d000d3),
    (92,8192,0x58a6c4136ad9163480824d9324238019c030e010100e0db5b4c3d6054133cbdc3949c1e0467369983ace060e00d32018830de030e02fbb303982fd84d642332)]),
    (1274,7,[(11,256,0x1c3ee37612206800a2220)]),
    (1318,0,[(128,4096,0x22466ff4de8f4ff5e3c4cfe65a1da97cc7cf98154987398a681598acbe932b1f65f21f04a09122323a05e4fc05c9fad1a2f24312fd835d107b0387449b323183091fe6c680c66702425621f220ae7bc534b790ad177b888a8ae88fab049d0c4e06e8894d053d023886b93f00f00511019400f1),
    (86,8192,0x6629ffa63b947ce7bd2e1dd2872f68d492f25f90f41a90f190b4405571e73d25ae7cb938591f4e79057ed4328eeb16afd2a3dc397017d208ab91bc4c63aabb7)]),
    (1353,0,[(128,4096,0x2d921e210ed40dd4ac419388a804a101813420d25d5123023e0944f64e0304e09c6a621fca2be809d4bca5fdae85a860378523dc99dc5a08d354f0c5440d7a1d40f6098f08d690c5a96e084b2938111d38a528300826b83a080c4073a8076859a808885397f0061065104410202),
    (83,8192,0x143ae020428c9321c40a226802274088e88faccca5328da683e8a27ee067644b81533d2d309038230e4659a02ad12faac4b121451d404d2cad522)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_1358 : ∀ m ∈ [1358,1402,1437,1477], Handles 1 15618 m :=
  rows_sound (rows := [(1358,0,[(128,4096,0x819003558f7808b78bb0acf452309f928c3505d043b214d2327083d23ff51e544e702c904ed12112329224d112bb5e301ed91998541100b10471081235703e3628110390053026b100500e99171b291025911f900fb60375189003710210079206510032039000b10290),
    (83,8192,0x153708a121e8c34206ab58d22ae2cb504c39374c4beeaa3172acc2e058fc708f5c49788e6d5eaa03c510788a8bd469a86d713999212f9aea22591)]),
    (1402,0,[(128,4096,0x6511c8f5bab02c721f521ce1d7a393d3b1e195013b4144460580ab83b7518f21c85ba72f4218c163082361078e654125a41c8730c3108625412ee104874c87240144400b0138412dc72be5312125e12046072113e921c41c2b144307800d8100c205ca01e3072100c002c4),
    (80,4096,0x46274ac160c47d43ff0089fa154302e04317c3fc68a873822984bf887b810ddd539809f866d5578b54f80e5610f52e7b1cbc3610968)]),
    (1437,0,[(128,2048,0x78650e82a693bc89a614c90edd76e8f68440d677cafc922d8df0e990abe1606bb803d70b372194815684b92ef8865416c289d0bb9185214e412a0fd735f43faa5f4450886f4168a0615241026122700a4455888a424624c841e100970bf00bc80d082f1),
    (77,8192,0x465780c88a41469045962101c10205cd2455a21ef13a4045ee453d409b89771d7e22eae442a0afac573e401514eda872849308d594)]),
    (1477,0,[(128,4096,0x238c899648e0510d81ae60b8c014c73c46f4db0191d985509d318058cad5864657eed9270cc6ce229a98c5747f905881292a228e6183ca2d49bf514333a928c110c41f2600c32e3316030222166111232324268111e6067613130bf912e30f7b0d9c07c30822025304030213),
    (74,8192,0xb8cd4cc8442811a1cd08e48d63fc3458183404614cbd13758184785e626d5890b661f498a5a627131c819c78d7b1ccc034ca481)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_1489 : ∀ m ∈ [1489,1554,1578,1593,1606,1678], Handles 1 15618 m :=
  rows_sound (rows := [(1489,0,[(128,4096,0xe9378da8c8026e515b0be6038e21ff2aa549ac856f3070031c65ce0343189a001345cb3052060a722e04403354032a6279336803850121c1d532273160009c015c319631ab00e2323e41a202ef51ce0109b10920fb01c9011e50920094c08b10a70025003a201c20090),
    (73,8192,0xa009b02802320e2930a3c9f840f50468211f0030f4156e6007021c91cc815260160613d994bcdb24c8a30137024664b6a04e53)]),
    (1554,0,[(128,4096,0x58f28e830c730aa10a6438616050515156661fc015848220091107f72f00ff12e005693c806922590532883265416543c02242412027e84422148008222d4920e5328202c03a651580010027250b0607a2080208251246184204a51580094005e208e00925050201a00140),
    (69,4096,0xe60260852e42e92c3740a540cfa5af45940047607ac9a40525403b203a0b6a008f602e069d4906884d2030eb)]),
    (1578,0,[(128,4096,0x43019496d982fc1a1515d50a2616720e7a08980248810e80af18ea803e8e2614970c0201738ce4896c0923a0c508f581a180d0092818a58828253d00ac08f8b211c1012a10aa018a004a0007105860d4300218f528590ff0b0305e20ee5116010430262050003e0058503e3),
    (68,8192,0x1ffccea803b52b82097740cf4697d105518adc000438f2321e82188015860c84a49b814c67ae224a10c380d044e180)]),
    (1593,3,[(4,64,0xc05e1)]),
    (1606,0,[(128,4096,0x93901bf1865428b02ab101b008722251485a159421343ab04c144ed405d1843287574f5103112e941011153009fb377110d10f9157f10f91225120d2117434b402d143b11651243400510b7428d12bb311dd11910bd01d770d500b740c110cf300930ab0057202b10171),
    (66,8192,0x4fa815b107688eb4530e42f5a45f8afc5a09a2697126e9056444ce43ab003789e9c48a62da726cdb08b69032603d1)]),
    (1678,0,[(128,4096,0x191146d44dd1c3303e734f112bb117d11f513ef472972c71861621d16e34597b931433310ff030d174d109f86eb11a1019b10cb73ed35b5353dd01912391327423d217dd08d134d1341733320d502d110bf11b7124d70694017415910bd103540a3a087009b1021201f4),
    (62,8192,0x34044b768f81104888ccd8e5ec101466a8476499fe453163bea12550b9a812d122a899c44432a31716eb8ff)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_1682 : ∀ m ∈ [1682,1738,1750,1761,1822,1842,1857], Handles 1 15618 m :=
  rows_sound (rows := [(1682,29,[(43,1024,0x17a03d07725e78ef278a859ca330df8287919002b890e017110413a8c46101883811380021)]),
    (1738,0,[(128,4096,0x20405f980c028f019be85cf281b1d5610681ca78ffa8e4cf86bdb18ba0024035c24be3920085208ca38d511e621803af5092321a82036018e099652705136512648b1186c090208f50808087b0947387e11f1623052a180212c4096603c30f610d4406c004e203ea00a403010020),
    (58,8192,0x2d18f0833832a9764663c39e0e4712312b205bf02d3e27f04a607c38639d6f02e9447ee218784df803ba3)]),
    (1750,5,[(6,128,0xf09643d878290)]),
    (1761,0,[(128,4096,0x1b685eb49282071c96a6f3e490dc418391ddc799cee50cb46a2d29788bb8a79f80981f289112c0bc48c292289ba78882f886ba127c0078af9e89309c490fba1a888451061c14b282cd81788e1201613f1d3526081be209611d4710420d770174015807a1071403b1021102c100f1),
    (57,8192,0x152156b0bd80a7c447a412a2db00c6141a0b1b2230842893f8e68353e590f4ea382f4555e25302)]),
    (1822,0,[(128,4096,0x2a862a54d31591c65464d76689be8c0c90a649b4db044e8c48e459dd201d437d0f1d0a14d166604e908e1e775bbc444415b74234979a2e16788a4b8eb8a6bb9d2e01ca04fd9f0d088b8c8e8b8894bb8aab8ed890990e7a074a05880c0d0a6d061a862d06192f0271045100540233),
    (54,8192,0xbd1a307b431d160a26c995918bd7c46aa8003057dbc404034209f370208b06c58726b491)]),
    (1842,0,[(128,4096,0x16d359511fd12ab41c718761b5804906196128f038b12dd117f33d311fa115763866395148d31a6195874091ba759b401844058128401ea195801c03007104011f404517661e290d632aec250037a029c01165190822a31065194315250468056603e0070002e3032602830160),
    (53,8192,0x52a827f840ee27900141b1a8ca4ee01a662541a30847c035616425e94c01b2024b8002c04f40)]),
    (1857,0,[(128,4096,0x18904ffc80a9484b73b6804243d424aebd267c48a08ec62481210e048c50a14b1d4619c66885d8867956b08faeaa298501c913abb4ab86f121d882591a20855689f0a3b88c2a87f91f309fc58703948904b10d6e924c040208588719017b84e7048285e91f00640154029100c1026e),
    (52,8192,0x6691401d43a060a4891a7791a8e405552e4ce5488d424683b8ad1915d4940084af286e7e)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_1873 : ∀ m ∈ [1873,1917,2102,2118,2238,2277,2326,2346], Handles 1 15618 m :=
  rows_sound (rows := [(1873,0,[(128,4096,0x757827ca37401c412f49b0af60241804638d43a036b09031003991ff13c0476af940ca56c98637a00646fd1781f3dc7d005d5806f14a00a540a1cc208d5240100077002a6822283ac10b4c3558a4801b485780238c328978cd80cc80e89821007594f0dc30870055007f10523006002c5),
    (51,8192,0x7856817c12da0e5e623c0052058040f7306a3e41d51d4c040921e623032f026e1138a09936)]),
    (1917,3,[(3,128,0x149960884)]),
    (2102,0,[(128,4096,0x3c187df92b1125b20e13445250d055133ff08536c272a93068190afa87f09eb240136e3a087385b607916f907fd338f132d032d001f12b3232b12a713f12387219340fb10bf1011030d13d53003029b00c921af20ed20fda08d305b60d9405d207be01d70818019100510053),
    (41,8192,0x4bba022c47b60ba3367d8407d155a03131fe375021ec241c520204877)]),
    (2118,0,[(128,4096,0x6e6170274667672a9be59eb38524c620c0277c674247d4b870f9407fcab4cc0dc2a456054dd14c1648a66191d44cd5dcf9fdd855d443c840cd6b4151600c6113f8f5d49158b8cc79c0d3648bec0de0817049c07f4c8e6073c816cc2b400ac0494005c813cc104bf8149af02900230),
    (41,8192,0x9d3040d993e655ff335b335a80aac11c3291d51ef9c125896a63e35)]),
    (2238,0,[(128,4096,0xc85091d5e810823528d5b712697003700e90229060b2805075500b536fd35e326b508ed0527694fe287929b52c30593019d237161d9025124a53433364160bf213d040d00410419219f0167318b320f0121322302452263b0f1616f5131002960fd502300a9b005003b00252),
    (36,8192,0x1354888a0229507b8467cdce249b300da82114133648c30)]),
    (2277,3,[(3,128,0x17c8889ae)]),
    (2326,0,[(128,4096,0x3e7c49e4ef14510425fc7cd50cfd8c84b36c1557109746d4471519d4bfa2c8bb58a2f80a69b6fbced884fc87681e7b880a17898d1b9289ff3e113b714477081b10b10d1d2d324db123730811189212da03f30b7101d410940f31105019340b7806b10131029d0851009401b100b0),
    (33,4096,0xca9405d22ca04cebc5a1b7be57b97696fcb91873318f1)]),
    (2346,0,[(128,4096,0x2ec0268104c1ff92c7c1b742da5176f295416531bb81c2841b7017211d904df034f13161be0499401b402b31889009503c72aec281149de28221859316f28562abf2a3e19d9008f28a31921313f0005107601611829408218f4188810763031404d0ff0a62094001a200a60042),
    (32,4096,0xbd26b6c0b202e5cc088359c03e0218e6a4e3b6e537c3)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_2410 : ∀ m ∈ [2410,2433,2522,2578,2589,2762], Handles 1 15618 m :=
  rows_sound (rows := [(2410,0,[(128,4096,0xfb42f7cfd102ee9a41027154b7d00648818ee30ef5030a4a72d16a4c41473cbea2268c6788ab2a3b802f04db117fa97c09f8ab3a9e534e6b7c522a0a94011101b80a37506a0869091f39c529c8099508ae393e20ab384d3837202418a510f030309c211a6012709610600006402e0),
    (30,8192,0x26ad4d9821ea9e752e3c5e34fc14b4476274151901a431c61)]),
    (2433,0,[(128,4096,0x12df0d18be8ae444a7cc3db622402810443293d2246281d843e2145f9526849a8927ec83234c15257c8b7057e49b455ff911f103a941434390408e167041a095b104e1ce374170858446609f8bd50c29191880908aaa018204e0831c054589a2037d8101017b80608064016081090f),
    (29,8192,0x49091f3d49df42f12c1164c7b097e8ad893944feee1cb2)]),
    (2522,0,[(128,4096,0x98c112a2db604c628561cf0217819002d7048603850055a66d821f204d047bc36a82414350c5780051ea0b67672304c164033bc2682131e047430c414a024d02270201a14620486216c334a20b4015c50fe10e802c6019081d2103e704c114a506600c230b40032101020340),
    (26,8192,0x725240f8057830b84325196705730a33e1)]),
    (2578,0,[(128,4096,0x6d522d62231577225cd2039444752b8228e4d300b4822f27a1510b720d2ac3398a3c094e639e621e3cccb8089ac8c39b1284bd6fb85d1d4d14a68442052608e9b572944998d509f949215b3880692009b038ee083f307b590520e1202a088a305810f02a4042103c40b410662030100a0),
    (25,8192,0x3378cc914cf416023bae280908876784213f)]),
    (2589,0,[(128,4096,0x9fe2bb4807e575914a6438411bc1d1112db135143c0206927ad14d318df45db141949d8419b25f9136c124c476a20d4520d117120b7421c12d5123345727461429c21d61306108a240781a7400821bc4306205020d52018214ab09c204520241089704b109c1005102f102c1),
    (24,4096,0x368acd445422edc176a15b419122)]),
    (2762,0,[(128,4096,0x1ef1b088c6a8d68948aac9103b4252001140c3d077b86ed87fc8a0ad7345a22c658ae005948b02138428b2b400a4c1a0019352b8638ac08ca197e10760aa9003d10c4229e029142371a06102c1026091b097c1825084100c414f086113e5196d02a002ae0ce1038604c1032000e3),
    (20,4096,0x69a11c834fe5490a89cd62097303)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_2773 : ∀ m ∈ [2773,2790,2797,2914,2946,3105,3193,3238,3325,3482], Handles 1 15618 m :=
  rows_sound (rows := [(2773,0,[(128,8192,0x91c3870cc36cdfa643d41ea63db3d8d0ac1843cc1f01fe7092bed8f60841a0758794611e925b9a045443c61c32be8499338e016c48fa61cc511010f95060ac757c2669929d827660a66161c8701048ea122318b11f135308a5014142ba60f990558c0e661de603f98168c09880a6600f1809cc04ae0151),
    (19,8192,0x109a1fe41234904bb45278cd0e313a1fc1)]),
    (2790,3,[(3,64,0x370a4ab2)]),
    (2797,0,[(128,8192,0x1ba9b521e31204c93262816ce931ec7e1407c49919976057c9bc0c55d1838115d86088bd5c045b936c11cdc14002c611f406808b0c78528c322076c021992f342994f0c90201b2009d982a87f90a80a2521cf104580611876e002d30b7c80c800b63fc2a3018b00ba88580c13ac02b001428164c0600020e),
    (19,8192,0x10ae4a18d2a2024803bc9807805655)]),
    (2914,0,[(128,8192,0x14e4892ab65a6ae5360b882ca37f2524000109a05411bc10a08448824c864ad2048205888308a0ef091c846d42216a1c8002b911ad64eca15e099584448236672fd392d8872c848c901c5015040cc212e11e23884042482032711d380c083b421e69078203304244e030704e3803100b460260),
    (16,8192,0x12a8615a486a097a2c4cc25581)]),
    (2946,0,[(128,4096,0x340cf080c581f7959018e09b7918aea2410e1382ef08fd9e1338307f288548d001cf0ff22c002e363e53680448e4c054c6e09202da207c0524019021fc557e63e634c42098e10034d6048401f623e8222000043236301400fa3080007a20d0307c0074506a00b280642028602c0),
    (15,8192,0xd070f4250932681639c51540)]),
    (3105,3,[(2,64,0xd0e01)]),
    (3193,0,[(128,8192,0x127c30e33bd4e51a2c77527649ae1d8bd2c662314c3b2ba5ce847db58680633bab88d4c9603fcc24651a15a01ad4f0b9d28683159d12198ae825adb1e9e049c8f86d10ef9239dc00518bf0ca4cc381604a8ff05e98f7d882d213a25e0a9502c087e5c1c54238600fc8528c1c660b21063e01e500bc202a7),
    (9,8192,0xb544eb831f3a83)]),
    (3238,0,[(128,4096,0xa6bb2bd259d0a9bd41b7a297f9dd4f617c6311bb27f30e309ebbae0423b04a2e9a32baa0434b2e644231b27597540228e3430663cf7c481c561d04c4cfb28a3c08a3eb95ac9968106d124b19dd006a0709a1188d9816eb8b2d03d902c882b805e889ab81fb82d8833a025801f981895f),
    (8,4096,0xea77edf419b8)]),
    (3325,5,[(4,32,0x66779b1)]),
    (3482,0,[(128,4096,0x1ac0b321b46360c2dba219226380db21fae3bd219720a8c87b022163b8c136c21ce0758384c24fc1934178c074e67ea120a003875ae180e48504428145e46f405ca04c0116862b613fa42564232a2fa013262ac20dc01ec002cb126618a11823064109e001a1076000210382),
    (3,4096,0xd9a0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_3562 : ∀ m ∈ [3562,3646,3690,3802,3973,4090,4102,4222,4257,4358], Handles 1 15618 m :=
  rows_sound (rows := [(3562,0,[(128,8192,0x8fc085f28c314d2e102a32700d1208c8410030b7c908044f70420c22b805485a9ca7447085418b94a762008418f5107a44fc7694242412018630496c405410a208799c3604028115f389f0849840bc41110914042708372009220270c4204fc06c210a10843857282a820f4705a0006040c420020),
    (2,1,0x0)]),
    (3646,0,[(128,8192,0xa3ca1b851afa2aa7d55a93f4f99375cc942232312ada07d4034e285f4362b86d509ba2123463fe890c551223e12079da4ddc1a283ab7397a1674442681c56256e81b5034e050d3131a0f24490a21a5409db826dc14a47c3cae26140a9a048c02ee82013054a0444411a001b602b880e4403640232)]),
    (3690,3,[(2,64,0xa0222)]),
    (3802,0,[(126,8192,0x50b8c0b8f45892527030020a48b5246e743979e118284694530aac052cc61dad0730941311dce5c6733f02dd84e38226810a518ef90c2c88dc523d3848085d0402e12281199903cc602c111400c4987980332413308dc045842088d0fa205a900790062406610f0890815180d5a00c701c11f)]),
    (3973,0,[(123,8192,0x9570541b1db01eba066a232d948071f884fdf34050f042b9868818930ae1006871b54c60c06b822dd001d8f789ac07bc652ca0b400db8082508e033b90003c05f60381c16018470064863b9908f00b3983aa03bc61c8b03cc047401b09024805107f84d8c17000860010b014e401a00415)]),
    (4090,0,[(121,8192,0x14e270964a3504a3c2db8174d0ad0114c04fc24dc2f811b911ad39da02370404121c21415101262045417124578252241ef22319cec54426102a48239cf91641450b458528438460d22be0b870f60915a00f06378110e30e21c4b4e0c0103c304490010216250572037b40184030101415f)]),
    (4102,0,[(121,8192,0x50de404e3041246eead5d0c8a4bcb42253f2de5f1d3cc8923510aa47f921e3d584eb8914754ce83b512e6f10dc4af225e713888a1b5476ec90fd15689f4dc43285251fe10b02bc88f9c84e64147411e804c49f8da5025280e110f48865440de21b300bdb860c815220754076b803e009220376)]),
    (4222,0,[(119,8192,0x4e8695f65bcf8e251938028a8d47fa21de04647c7ca82cf1189d2c9694d3ad5f444c96f68fb995dc16253c7a62a952deb15a42ca10bc8efa06e913f393f3faa9eec4096000f100a98ed5c8d225cd612795f12d903b403ae22eb5071d0564437e818f301fd007c413a806f1016a01444032203b3)]),
    (4257,3,[(2,128,0x311171)]),
    (4358,0,[(117,8192,0x1c9a716f057389d24004a025368bb89064c1be80b9840b938ac9e6226f9040c9068c953a0137151888315069e488f11ea91274d22a02c51079801c40b16613b31b79867c460220f512179106c47926191102ba8ce4039a4183006c8029c007f20250015a027480c240415)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_4621 : ∀ m ∈ [4621,4722,5118,5245,5278,5657,6182,6433,7217,7654], Handles 1 15618 m :=
  rows_sound (rows := [(4621,0,[(114,8192,0xe833b7b52488bafab7239200ff0bc80d6710900adb129198f0cf3214284c8003a311000d0d4eb406139108893180ea60574934e989cc978e1800140418216e90ef40bcd214b411a002acc7700235b1cbc851406ee015d30aa005e8c0ff4151000d80400c14c4bc03e00271)]),
    (4722,0,[(113,8192,0x21b044498368606a37b71a75946804226508f1889987b46716271912baad75c00b2064312ec246d00550818749ab00658098621672a1b0c5f866bc318e10b9005f9853632c210e60c40ca1f6501d00232038c605800b30012ac274600a606b18008001400382)]),
    (5118,0,[(108,4096,0x1814a65ce444dfc425acafb44818093a4afa0a961a899cd3f827e86dada45948298cb91f5c5024b034f51556391932326290275b695612704cd361930e904c9820394675077308590b9006d2095c21b8113307100a320ef604920655029b)]),
    (5245,0,[(107,8192,0x13e9412695b594f16a843494a5806eb25eebf0052b0a5f0210036de06d8229209c2052c617ab8b280b200a30224b0a710032a01d1029a18d58af89980194c5a3308c01110c5c6022d903830204061800a623e0c70048c80d0c2240028002848144c008003f5)]),
    (5278,0,[(106,8192,0x7ba2f460ec26f4996908f17d790f274a8a7456da0bfd11da8a55c86f66fca9327d112d181b450702e3cb7283a9a64879e6ca7802c4fae86c3d1ce8959d02e3a435019cb0eadc98a232721fcb830c437ea0f3911cb85fd029aa0c92be075007c881ed00aa20250)]),
    (5657,0,[(103,8192,0x6a8519088c78269c4d3406afa3cc0067e2f32709b823404be80ca0227902b354c7447d602d781391146c4a1300c7008e8052ec412213680fe046d4e3d8004098bd00346616e112e80c8c036820c800fb20474c232006f006e10064800600425)]),
    (6182,0,[(98,8192,0x53e49ca26bf5829dc49f50c2a006127e23b64d0eb2bc89eac42f632b82cae038268b721f2a063e069606c922d5900c44dfe61c50015c9da40c2a022d021480a968146022341bfa04e4050261533036e837440bec12120348022c400a004f3)]),
    (6433,0,[(96,8192,0xd6e88b7934125ed281fe30a40188ff7ce93875a12683e28156c0f64d2bd435b25e9fa1fe52835b5d97f8c88a85cb6390987fe46aaa409b1ee22f203c8dd90746235430a168970c88c60eb30da5055c7f83b841e061bd43e0df1075982830072c04d2)]),
    (7217,0,[(91,8192,0x116942105bfcc34d33f911bccc99a642716a80a2e194686c59527319a0483dc42f5149ba868642142502402098d5543d08389c0baa02bb0302414f21f1101f540f062693045206e84186a0836007102bd4144202f101993f)]),
    (7654,0,[(88,8192,0x132de4d32251101cba66c584a84c5082ba063c0756869991f09a0e5c0c60afb4076a1df4cc66c8ad7157a8984419e030d422b892b4419e2291205e80cb4c0de0197103dd053443ba2075005e902dc402e202f2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g1_7778 : ∀ m ∈ [7778,9106,9121,10642,10938,11862,14422,15409,15618], Handles 1 15618 m :=
  rows_sound (rows := [(7778,0,[(88,4096,0x1b1d47147a05df1f5d1e9e299d15c7001419ce19bb1afd1db70df555781a07148a09790b3329ff01c4084c11f6d4050804ba000c014e142030ce6146b1be2290111e30f2202c80b6a0a41064000e3)]),
    (9106,0,[(81,8192,0x6f50a0384050f34e10cc1a65a49c06204232d19638841426d8333c4827045f4459212f208e418fe02344115900658cf894043e42018402909168427c61b010162063841742078706f4004840c4204a2)]),
    (9121,0,[(81,4096,0x1f409a7ac23b4a62c26a08c345798968cd92b9f88221b0b28f9d94c10fa006038954721c767de1496431f30e541a280a86141614ed43433dd32d1208e50d03022903a403a202e304330081)]),
    (10642,0,[(75,8192,0x126c151c0ab981a70ebd627e8dce1bc20d995344283a122518f44732c70879ae8a795d9120c299821e22ea34b5839a8cfca68a20ff316b2476421b070d214f0bd209ab0030e17670b7301b10091001a3)]),
    (10938,0,[(74,4096,0x8897903058df1158e15960ee78c998d1c88faa418f6c45616007c356204ba56eec0ee22fe2068234a23ce65b081ca00da03b683d6e070011e223c21cc51249014008620620)]),
    (11862,3,[(1,64,0x1192f)]),
    (14422,0,[(64,8192,0xbe53428ec64f431e615127e997a6c4a6f26dd033d037f427fc04cb8c87445688c527e3db511b98f02ba101605c2a3c942021f20318815e84e6a06910db8809c816220373)]),
    (15409,0,[(62,4096,0x2ca5f56b96827588e04253188f96ea94a1b474bc518f6981e933eb3101a76e1f1b14f981e305c68621171889e1182291f29158ff0303022902560622)]),
    (15618,0,[(61,4096,0x6e6872255ffcc16d8c4c457dd52f13011094310e3e1aab07f9e111f8e00218354ec02c872826f201705328028a329c02ce508860da5022203250b800582)])]) (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem hs1_0 : ∀ m ∈ bad1, Handles 1 15618 m :=
  (handle_append (handle_append (handle_append (handle_append (handle_append (handle_append h1_1 h1_2) (handle_append h1_6 g1_9)) (handle_append (handle_append h1_10 h1_13) (handle_append g1_18 (handle_append h1_21 h1_22)))) (handle_append (handle_append (handle_append h1_26 h1_33) (handle_append h1_34 h1_38)) (handle_append (handle_append h1_41 h1_46) (handle_append h1_53 (handle_append h1_57 g1_58))))) (handle_append (handle_append (handle_append (handle_append g1_62 g1_69) (handle_append g1_70 g1_78)) (handle_append (handle_append g1_82 g1_85) (handle_append g1_97 (handle_append g1_102 g1_114)))) (handle_append (handle_append (handle_append g1_122 g1_130) (handle_append g1_133 (handle_append g1_134 g1_137))) (handle_append (handle_append g1_161 g1_177) (handle_append g1_178 (handle_append g1_190 g1_201)))))) (handle_append (handle_append (handle_append (handle_append (handle_append g1_202 g1_213) (handle_append g1_218 g1_226)) (handle_append (handle_append g1_233 g1_253) (handle_append g1_266 (handle_append g1_274 g1_330)))) (handle_append (handle_append (handle_append g1_346 g1_358) (handle_append g1_385 (handle_append g1_410 g1_437))) (handle_append (handle_append g1_457 g1_498) (handle_append g1_505 (handle_append g1_526 g1_561))))) (handle_append (handle_append (handle_append (handle_append g1_598 g1_658) (handle_append g1_730 g1_762)) (handle_append (handle_append g1_826 g1_877) (handle_append g1_946 (handle_append g1_993 g1_1090)))) (handle_append (handle_append (handle_append g1_1201 g1_1358) (handle_append g1_1489 (handle_append g1_1682 g1_1873))) (handle_append (handle_append g1_2410 g1_2773) (handle_append g1_3562 (handle_append g1_4621 g1_7778)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_1 : SmallSpan 1 bad1 1 1024 :=
  small_rounds_sound (xs := [(128,0x400800c00c10c00c20400810820000800c1081080040041081040080000080040081041040080000040041040000040000),
    (128,0x810c11420c00801020821000401011001400801030c11020410c00400000810c00801010c21000400811020800c10c20c00411010400c01000000c2082080081),
    (128,0x1410801401430c01801810401801011000810c20801011821000c10401440c00001811411431401801030c10800c01441431010820401021001040c20811030801411001400410400c00c2102000),
    (128,0x1c20801000c20411c10401851841c00001831000c01451031411040810c21401420800c11020c00401401810821431801c10811000801c01021831451420410400c11001030000c01821421400c2081),
    (128,0x1c01861831840400c12010c01441422002012001821411c31401010801001850c20411800401c21020000c11812021800c01001c01430811c11411c00801041400c10400c0102183141140103101081),
    (128,0xc02412401c51000812041421810801800c21030401430c11400c02021041c40821021c12421c02010810802001402412011002002400401811430001801020c11822030c01011001421800812031c10800c2),
    (128,0x1c62011860c12072001020c01802051c31010811002411820802401c62811810401802801410c12030c01400821c01041021c22430812020801441c11011c01401000400c22022000001831812010c12001801c6),
    (128,0x2c11402802c01c11821c00c11452052030c01021811431831801011000802422432010402002042832411812821802400c01851402412812401c12800811c00801831421c21010411440401001400c2000182145)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_1025 : SmallSpan 1 bad1 1025 1024 :=
  small_rounds_sound (xs := [(128,0xc21412031401441c22812040c12822801c10c01c02022812c12800812c01010801002432442001860400c21421822842420c11030c01411801840821402071432400811020801c11c32411c0240101040244204100000),
    (128,0x1c51401030c12c42822410c02401821841c10811c02441450801012c21001802470402812012802c10c22002852c01863010c11c30c03001411812861801402001840811c20801022412050412400401011421c0000100283),
    (128,0xc02842422c81c20811022472410802402c61c01811000402881802861c43042800c22822011420c12000c02482801030821412063021811401802840802013012001c20413000402c83001010001c11421002841c01c3183141),
    (128,0x2452422031010401001811c03402401803402470c22022ca1c41832810c11420c02803440822001821413060811400803031802432021020412c10401842012c00001011042421002c11c12c03013021c0141300140240301283300),
    (128,0x3422413052402c40c12020c03413423070823402c92013411413402000801402033041811c31801020403072050002c22801011c22011002002c11423442c02c62841411c01403021030c02c12c02403430812053421020801c2),
    (128,0x1410802013011403002000413410402801803400003072c33411013402021003810c23802802c220030b3450c11412891400c01031833042c03470811c32412c20801022402431822c10402c01001841811c11431c01800c2),
    (128,0x2471001863411041842023401423823460c12012852000c01403813821c02063803c13810803803c01022040403451821012401001c21c52851811841431c11801c02422830c13430c03012411422403002841c4302282081),
    (128,0x1c02810802803c32c43821020403413043403451013811002413823802c32401c21813813c13801801c13c01c02030c034424930a2c11422c03021832450812020801413033012041400413000403c42c82000002c4180281384342301280300)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_2049 : SmallSpan 1 bad1 2049 1024 :=
  small_rounds_sound (xs := [(128,0x2403401800c12c00c03811c03c60823803821422c93030812c80804023801412c12022c01400404013c100040034b3c518120018030c3003851c31431002030c23022801042c72831843010c13003053060c01413831401c12000813c4),
    (128,0x1c42411022403c22c02011812c51802004033c11003c23c02843013073493c13003c00c11422804010c040030a1411400811031c12010802001c02821833c50401022882813412803831013401001822c42c23422042862410c2181341),
    (128,0x3c11412801403c020208038d1c12832010402004011022432454003014413003841004402811822802423c82850c23413431812443400c11800c02401841c12c11c03041452c00813820802051031831410413810401402c2380000),
    (128,0x2422801810c13420c01801c22410822884012404003871c03400804402c13ca1030412c004028438414000038c3413c73401021821c44053072413452401011803c32c11002c00c21433093821c33042821040c13814033800c02c6281),
    (128,0x4411822022424404061011814481801002400c22c22001432453493032c10c12c03813830c01423804053c32030811411c21400801032442cb2803810403803002071c02011832003c12051013c01003023432821824033ca301406300),
    (128,0x404803802841c12022801021c03012012003001001443812053803c21820c21c62452823c10c11810c03c02811802802c33002042062410814020802401c03051452c20414010401412c440000014024330a3882c0401102400),
    (128,0x3c90802041842411c13851c02400401033861410003c214018320334c4473c11023c02c134a3841822c03061013431c41811001800c24022012414422402004010c14002833410c03404821424402c10812c03c41410801401c2103480481),
    (128,0xc12412002400c04034012041c31424003424c42c20801413c81401843400402c02824003ca3843821861c11022812021c04422801013cd1003802004c24403014822c80c23002834c14812864804c00c01813811433801804052422cb081)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_3073 : SmallSpan 1 bad1 3073 1024 :=
  small_rounds_sound (xs := [(128,0x3454433814410c13800c04402833000821432c61804832c40813860802421c24813871420414800402411c01030002404804043011403002854c03c12481023c33c04084883421821013442c13c21001812c01802843c13403c0201143),
    (128,0x3c24801822c24c71002433c11812021803c04c23052c42c02422014c10c04c02002413402400811421c33c10803c04441414021400401031842c21c23424012032c14002c01c13403034441c01012811002443882802014422003020c2),
    (128,0x1c148b5001011c01001832023493412813401442012802003c52841820c14430c03024024470821812071434011804004420803004c53c43082860414410404831844400001031c01412804052c91404c44823812c33801021c73c7301481300),
    (128,0x14028140b2802403cd1021834414433824403021012873c33811003800c23003091812c21802024400c13c44081430c034b2012422c01042001c63c02410802403414c34861410401401034c13c25024c24c03433043c12c63c05014c0),
    (128,0x3c048348148a3402c34801025442474821c11013041001c04812824803c62c140f2c04c13422812014c02002800c03403834c15424c01815021430811800805415013825005400413010401421c23000002421843801c11411c0204145),
    (128,0x54344d4005031411c13001c01402823814862415023802812402805015415001014005405411005400c24c64843024c51812851800c13012023000c03804902053433cb0811042c12420801422c01c62842410402404821403c11033854c8),
    (128,0x2c01405802405462c44052043422864834421c21022884063414412834403401004822471c034b1833c35450c24812021443434800c14c30c02812002440822803c14453c01810814c20801803402481c34020414c10403025444c00004011c2),
    (128,0x1423404822c51c23024c81414814024801401c03011453492453002822413044001832402811012801c54c21002060c21825024c15434c04851810c11805014010c04005005025422430813012c2300080500541381200380040581141)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_4097 : SmallSpan 1 bad1 4097 1024 :=
  small_rounds_sound (xs := [(128,0x1414061402c11035012412c02405004073c35025831024415434845014405003051001c14855825421c02c31830c23405415815403c00c15800c05464401822012c62002812c02440812800801434091803c234c0414800403c1403000),
    (128,0x1425405813422433c25801c21413414813401403c04801c02421451023094ce5093012452412823005462403c71002810c22804011824c22064002c60c11813801800c03033874c014308148c1c4504080302344346201142040301200300),
    (128,0x4c114038a3014c03003061c62c12415032402c04001842041c23814853803c810050238d1c13455074441c00c25013494415445000c14400c04842023400821823443c12015832003c00801812c15412c0180041540040582440000404541),
    (128,0x3c74421035011415003034411404405831c15411c01023415403403025425c33c11013c02415411005402405c33005475c22815802800c13043821810c01803074825c05c10815c03c94810804802c31044073ca040142201403444302200141),
    (128,0x2c24806025805c13013005c02406015c12c05c06001004c13825085054c040158d4001c03801832032c70c12830c03421863050824424c11824c03410812820803402001812c24400411800403c12c12800003c05841c3142502488343),
    (128,0x1403435011841c61c15001c03c714550e3422425c91015022c53411003402415015125002402823013c10c13c03002810c02802031805404050813044cb5420801c74c45c42025410405403811422c330338024354f1412001405c210330a481),
    (128,0x3c52415822402c11003875832c04815814801c10c25805061c05821830c14c20c04865811445802833804c14001820814c00803052c33c32011812003410401806013400002812853c21852802c14412c03045044404865025863c03c42051c2),
    (128,0x38d6004866416011006006403422046072413c35013412403405002820c04063011813461803002805433c10803c02c428848d50104050020258554214238248444c2c62011415411402001035402053803891c34834012422c21024001c6)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_5121 : SmallSpan 1 bad1 5121 1024 :=
  small_rounds_sound (xs := [(128,0x2c02845071c00c11830c03c94825110821444034074813434801820803c42025053812c738018104034220018000064424738658234140b2812c23405812805803c82c11032c01413443045051401c26024c23c11841021c13c01c06014c0),
    (128,0xc144e5034c10c04c03025c26431810811803c75c10805c034a2803004420403c26001042c44415004406413c04833046401412011405481032005022c34894822051c350138150024238050d2c21014801001c22404014092c1301400300),
    (128,0x4450801821865412c42830415400401813821430001802003c43812823803424023052471425412815403414002802853405924862c11402c05811c24c14455801844c01c16041c04425821014c33c15cb1005813c05803034444404c2603283),
    (128,0x403403012805c24c13004c03c71422025c35c11c76031415c01402011032473c12003c04c64405015c11c35c050034b5443856011013451006006021c224138024064a6014026001c16424810c11c00c0480641344640400544542203306081),
    (128,0x6413822826426402c34873815413802816405406072804811404806063073402c11022c03c35425831c12431c01015414c25401002840c23c55821834c13496055c54c03065813430c01825802404c30811814401800802824c75c4203341),
    (128,0x5c35822004c12474c03835811c35804043c15c23c05081005454413824405c13033072415c024038140f1c10c13800c01c02871830822c03014023001440814080806434cd4015024c504140004054350118100064264318020134320050a483),
    (128,0x3413454072c13402c01011c05414811004805404003043ca6406426823440c15075916410c064068118224150d6802832401810801803c04c45102450402823023424413c450e28144028030134044b3053005831c41412861402c44c2201547),
    (128,0x4472413822401c10c03074411c04403815802c13023800812c00804833016453005010415c10405005c35c00001812021435961805035442014002006443834805c11425c02824895541851035011415002812471403812803803c42c21021c2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_6145 : SmallSpan 1 bad1 6145 1024 :=
  small_rounds_sound (xs := [(128,0x6434800816442416020801812401803036010406005841433c16432032823c01043026c46402815122804c160d3011414c01403006404406c32015896c26822005841024856816c16805811016c01005806c02c35831842421c23c14043c0),
    (128,0x6c05821816c11436c01805813445804022012452005012c414264a50028644a6c74003831413464811c31402c34804042443822802c93421c26033814453801011c13411c01002c03406456023071c65084074020c14826016030c0401600400),
    (128,0x3c02802021406431033016024423413003403ce6012006004415953845424401015051006415415835406404071840c21c22423834c33c70c15820c01c12405043c11c03c05814c70815800802c14c03813022c00413800406c1301403000),
    (128,0x3436804005806c15042801c26c05881013823421c11001c00c23817003803412c060444b34018358a4030c05025864892424830815012c650008058724118168e1800404004872831c54816024803c260e2031042482826011423c1603600281),
    (128,0x4402885840c14c00c04054c41c12413832401c06001830812c20805833031443c13823c02c10401825482c00003814c26c44423803011433001804c02c84405806403c62012832001425836813845ce2c468040a1416822825821401c3401681),
    (128,0x2426810806805c24032041810401806094092406c27024025c02836046c17426c07014004441427002827417014877007401402022803c15c13855c03c03422012444c31022003415413402861015401006013c44c22436006034410c2184543),
    (128,0x1435411805405473013803006cc6446072011422002834062454415824401414c05906431403845811c354d50a5805c65466422816843431c22806415c46401001c10c21c04822c23423825012c90c12c15002c00c0380480682340614081704),
    (128,0x5c12803025015c05002011023c14812004803c01013001001c33417023402c46c14066c05427437015c11c25c07000c05412425857015407006022411c02401830804c12046012c64c00416000404c83c21820002c168a3823c12c03c0181302)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_7169 : SmallSpan 1 bad1 7169 1024 :=
  small_rounds_sound (xs := [(128,0x24438d1002c30c21c14891c05c53834015840c12c24002850c01833052c11c62c00813893413810803803404044815ca0401814801802415046822405814885805c34ce68128364d4476801423c34023036c45c2141407140544400202281),
    (128,0x1c00801832406c13047030416c00407846054400001825c05405447026c12c16c01813c22c04441801863c73c17003c07425493813011423003802007415421036037404c37815411405407804c93446021024416434404846014cb6001014c0),
    (128,0x24064948130764010448058354a14250034a5c440360d1414451403032823c32c82025811c45803092805c34012014003c244b2001014441003015023c13423005883c05012865005c13401840c15c00c07044c65436814066801c15c3384081),
    (128,0x6c07453802481404c44046c26454431021c36c12826c03445861014427431c21004060c24412804406441c07831450c17434024c10c04c02052c27412850817427402c10802c03c574178174004040a780181340180580284241505502143),
    (128,0x4c55813005803c10c16830c03c03415873405cc5023491c10816820801c05001832412c32406810405c12046800005c02491822cb2c250c5862c64416821812034403031806812c06802844c55412023823025402877852014c0200381300),
    (128,0x7445406002c10402c04014c02421814001803417037016873403817003802406025827021c53454826017426005817003c41415801407411034802457402825014031c46c75002816412802017826401012001007c17815087807c04003010c2),
    (128,0x2c174b6823032c03c328420244048f6813866c42016802001416834863011403003813c04c14443806824c01c358a5c26466811016803cb5c11005c00c22862811842441c12801c00c14424032c30c04c36024413434400815862432c2080541),
    (128,0x7c52814802806c71002006003c35845012441c30c250040244a4843010c13c20c03004001c20827836863c12053850813c00807072421c05037820416d10406892402c30007814817c24807805094c45016835007c16401816077c07c11807c0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_8193 : SmallSpan 1 bad1 8193 1024 :=
  small_rounds_sound (xs := [(128,0xc04436045444cc5c20811836cc6820805c12435c06096810406806034402c72c14022c02421804845423494c24011432415414005402404c06013811c53806005904c72072031412c61406081034466c14826c03c42452022821c4102481602),
    (128,0x54574478448264170118170064048118048054d5024067432c16437835012c05003834086ca7421032011412007827411407403826405433017813005c15887803c15c03c03806c65427811007804c11c26812c44c01846801c15401c0280683),
    (128,0x2c65406024866c26c42021021c42826013c76c11016001006c02802006c32487054810c21c32444804033c30c15020c06443433016c11c26c03002433c20815000801c14007857451c00417010403c07037000001442406073c5642204182702),
    (128,0x74164248e1847401c12811c00c06402807425c04c50815c44c074108074054150868244304064c7811823432c27804c43c61816801802422c06044413424404028032415c18025c02402844011423407c14007c06c31418001405c78003044c0),
    (128,0x3c13405002403c04cc1826022c35847037464446011816001432881804902c22037025835504825081862c15037014812c048070030314120138320014058048778a6405011025004411853823014403001013c274254610040f0c23c13803c0),
    (128,0x3401404011034475c24003813c53807815c17c35c07806831c42456881017471002018047c22812002803c40c25126817c16804820c17c00c03025065470824817c11c27c048008164508030044c1c18015028001c00401832424c6000501400),
    (128,0x4415813075804405003815890c11843801c10c01c02812c45c364d2802863c78070807024c26434864440407014047004c118250b6424c07c67841815c01807896405412c14032c05407492044422411047833832404414024403417cf48a141),
    (128,0x2c46815836803c24026012417c22406003403c14005825cc3c05851814847c06c41807c26c14475802036c07c17877c01424838016c32c12028002c62c05902842011402007098404811024806436c03024426451015824c4301100300)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_9217 : SmallSpan 1 bad1 9217 1024 :=
  small_rounds_sound (xs := [(128,0x5c014148514054070040244134044040d3827423c84011023ce3814003807411014841007402822014058463072002816c52806817421c30c16800c03c47418057407c44043025411c25404820806c45113012431c10413000401c0506480000),
    (128,0x7c04808843014423003826000c18442827c10c07c03811c04405823807052443c10803c08425806075cb0408018828008418427021828407048818416408408801805432c27002854c114378a2c14c02c0204443241745403142240702684545),
    (128,0x3c35416805401444034811c67482414802403c230b5033418463401817843c14011804003c06825027c53c92036016811426806001866c33045002021413495817821402015802006c27811027807c26036873c46c14821017c36c0302100481),
    (128,0x4c01408001033c68022033833418437018013408007008835414412024405401004013812c63804008403c50c22008814478804842801c30c03037006c60826835c37c64c21840811c20803024c18474c06820411c10403015c11c0000300343),
    (128,0x4432877814820c13017803000c04812824804421c00811457c37820805034413c22807810407808043c17c23c040570664d1822055017c15007041817c01808035805446c26862c22422854046c14c26c08022c0241142709803240809801141),
    (128,0x8402428827013c37001822418c22408813422475c18805c08c15401803408c04026817ce3c14856804013c040060354d2c27431035861412025023041406836022012c02005012c644474150074044a3036001853466811006800c23c4580302),
    (128,0x3422842035094c18054031024c03834917c33401012021006414424023826407c22014415c24402003805417c04000c05402806060825c08037016438430817000801c24c348a8022c50413020401c18018830001c06403012058414c13004c0),
    (128,0xc08806013018c03006001c06c448208075c4c53c32814810404802803867cd2c43803c24415847821824403c12053c02431817811806c23097805025c51433067c56c15017055006c05822042c12412c04045812405808861404c2103486751)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_10241 : SmallSpan 1 bad1 10241 1024 :=
  small_rounds_sound (xs := [(128,0x2c42417002403c34c01812041436411806408494038003413c23404815421425c24804023c15411035403c05c06044001408436827092c12011022002c06546818427423c56808835478411008407411c35014477408825007c70c1302582881),
    (128,0x6c15817805806c01002023833402835073cd4c00c220174f5433822000c17c30c06073816423804012805426c24000816410803036c16406c08040415400407036447c00003024871c02431834c33c42053017c21446433002427457c17017c0),
    (128,0x8424836106840404c828118384148a2804828407d33812c47404813804805463c28821814411807843c14403c08811433446818806802421043062c26457419027402412c17062c02401409015014c35009007c66c2384203601342600781757),
    (128,0x3c35445053427c14c18044c07c03414823403c23051035431416424815071402024806413c06401022012c120050a5412c05401017038445c11005c00c26498011c35cc7028003490c16855027010c07003027431840811c17c71c0080300),
    (128,0x3407402013465440c12000c04c15809030824c08c34022816c12808880806c04c54014418c04404000403c58c19010001c17839009011c090030224354154b5067825407063016c26407813007805c16c12866c05c02401813c77c22041804c2),
    (128,0x4435866031828447013817005c718138018044240d6024814c54805812c34413c15803c04406486008018c58002046832411411402402c090560484168238d7868408c52036818c46804048423421013051004508412028403415cc807741),
    (128,0x1413402854c11404c09017812c278090074c3c12014812003c05434803882c04011004000c21857025427c11c36054857c05417015400c05c27001c22456860815c13465c00801c044448428230104030038a7c04c6183281409244804280702),
    (128,0x5c50808182804c16024020414c00406085807c60004013451c14414004401c07c71838412c58403025466c120570e7496c08833012425c34c43001c65412411812405403061803435c28819038806413c73867836403424835c55c04c2902341)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_11265 : SmallSpan 1 bad1 11265 1024 :=
  small_rounds_sound (xs := [(128,0x1c63864884824423c268264d2424815824804413c06811414401406807012407005802c01c55856016843431026003474c44458001016c51006098453426832025841c40c22888023412832010c13400c02008006c46814036804c24c6304081),
    (128,0x2c15441009052c04024816c25c98824804010c14008066c00c08805047824451c20816438c17810807808c01c078854104054028290384b3017023007c26402814849425c12805c07c11827009017c09005011819401805009402435d3380143),
    (128,0x1c068040158a7c780240044184344030280164e8001826005432423013448421c630024114324018040584120470674184074048469054140b7835c65407851033421414c36076c41403417823408c42021024c25c134a7812015c02007804c0),
    (128,0x2404809022c14402c058210284e3859015d33431019001009422845809095469016809009419426013849400c16000c03419402000823404cc78b5021c30818020805455014035002c62808010401c22068000008443814023801c1603303681),
    (128,0x8ca8420803032451c17811c004084078064464d3022824858c41837043013002817832445412805404444c950a3c48c31813821803cd5c25027812437803816408c25c03804838476945001428c150f7013c28c01417001402413c16833c0),
    (128,0x1432411802407416028009817409807076011426007853435c484e1035461412034848021403423861865418011028005403407847422c22011012006c17411007406c04c26075082c01854824c13c04c05054020c0645481544640401480400),
    (128,0x1c48806030c13420c02017895c70822005c93418c36020813400806812829449046800416c60406002801c20009028c07443825085011c15009013811c03809007c17d97c08033454c12434019014c0900400983941441802440940709181804),
    (128,0x8411822805078406c37821816491804897c74443c47815412435407808423456c13816c07478413808402422c36051414c61405011032415c15005c02406408813c11c53c08802c044148170248044010058a3853438827012846c70c2700881)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_12289 : SmallSpan 1 bad1 12289 1024 :=
  small_rounds_sound (xs := [(128,0x7426809003426c46018026007413411013407402001009005417448008465404c34831852c09429821c30c050d3859413c09400819825c24c10804c06c19814819800401c04807415c074038490f6415c5282302640886783844346301281300),
    (128,0x1c22803048c52c65036027041c12444033821c02c96015027453816003807c15014025007c05841822052c59054017024c12424008c34c07011807006542403003445448c22867c21425824858c17438c09027c0141580803203140903901681),
    (128,0x2421413801408421032049812419805025c32409c14069c08406435012c14422c050010044a48281d5c14415c04884814404802026401c40c15830c04c58402010823428c62002837c40815820803417059877813407805810404c48ce580000),
    (128,0x5417450814c35408c10808c03c09459021840401c14821c06c31459014c18454c09004005c21834809446c23028092875c17432813015c03002807086c01813831806419095048026407412057402438013828008439413079403459c3381949),
    (128,0x2c54431815014c25001801c65452414002404c14c63008834c04412864402c48c51033c81418829056841407024858813c48801027012c37005072028c25811015805432011002008c13404846828c06023094040c168188f6800c06009038c2),
    (128,0x9418455000c19400c05845c24404812014808425c12005c03420807818448414c878004184004098028234000018474d1c22815822809c19c23043839c07835819c11c09c05808855468414038401446067013814c3380700780248502402345),
    (128,0x8c01824808c37413012803007401807073c56438c23831435c15448028c15c08c06072c46421428012866c13c48001416c01403811036402c33806452415425033c32401027845414435409841013441005022c09424833063c14423c0501943),
    (128,0x9c03437136cd2c39c11019c054468b1002010c22008816042c23418803400c13054095810c05804841c32c07010817003c244e0808825421c27876020408814838803c01c028360054068078f8488c24024824c26c43882824018c14004814c0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_13313 : SmallSpan 1 bad1 13313 1024 :=
  small_rounds_sound (xs := [(128,0x5472805836c11c16c07824451c06411836409ca6077815049419437803829409c55812438413815803808405031818d61439411809405c71c67022419c324030184a1425013005003c54427003441419c36004411404406812039c16056809c2),
    (128,0x5c09473812c32412cb3801022405439047441c51016871006414848022c16402c07850c29455418015403c80c18000c04422846060823436c42015064410812000804408039014813424809000408445c27050003412827835c13405c0886800),
    (128,0x405819075805c51c17131c03c19818829803c07024834879c11838817019c070088040254088e482601a42600281400244181280180a41300480a00a408825877c36443c538388124388090e1425c27c28048063c91413821405c17c07863c4),
    (128,0x9c6241580240142a0730190294344330088c1419014009001403444865019425001024064c14417024404c03061012029407831005840c22017002008493426817820c14056803410c03409827802c11c30818102c08410808409c36049801c2),
    (128,0x640080200a406c08c458504144104050148244000050074344a4811844803415c38016c43402818002801c18c250e7411c07401838c19458c04045c0144445583803750a0c1826c25c83823038464c46c11816c01433801808012c5800581345),
    (128,0x5c48854818c77c24c14804c02431429803c57c170aa041417c01408811032426c78809819c29802048072411023815c62408833801019c01005042c25c0285a028826c32c15862c0741881a018807400c0a007c06c20824063c16413c0201081),
    (128,0xc15486833420c05c96011853483416003402c19020809512c09867019010409007005838401846801c13c21c048430474658228370b3c18c83855813c05808074035c53032827c654218298394244c402281181541180280940540400982300),
    (128,0x8c2383a016448465c2a00a028c164f1815c18c05c0180a00a41381800380a408c3a81241142240a806428456c23018c21416413006401406c05808c02c444b4002033c550f7045024c24421019469c75011005004c14407812014c02007804c6)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_14337 : SmallSpan 1 bad1 14337 1024 :=
  small_rounds_sound (xs := [(128,0x7c194090c2c17c02c08820c05c168a2020825c07c48813c24430818800803c12003c07420416070404429c4a040007415415025407407c21842454402825017c13417c0500281340280a843841c09c21839893c7244a029c1a439c0584308),
    (128,0x3c084568018284240348f84b7c51812811808413022804028401433843019433004824005417812057805404c248168b9421414801405c44c06898c89416838846019406003821022418415058402407003811007c26813806807442c2203941),
    (128,0x4c37404005038c19c11009c08c06403874424c2201a012000c1441a004400c05006033c84c0342081a015c7a000803412c13406028c10408c09031c23c3a41601a409cc8006001c0945a809024c53c23046824048431839017843c12c69009d2),
    (128,0x4405406102801c06cc5012066414815004806407c33045c47408499817096c19c59807c26c02431817881437c11807c09c338240b2422488067923811423803022409c25c11035c014164b3014441409c33006439c07421028058c2203401741),
    (128,0x241a81382a802401003077811c57803818097c46013806006452854070c15c30c05872c04440822023c37c37016087005c20802012846443c22000415c104070d3c15c00009845437c12835035077c04091843851c25423052824415c5502541),
    (128,0x8c07866022887c79c22831833c25846019c17cc9c06002c63c118228284c3c0303781181a43180780403244801280800543582681a84a423016803006c7580700401a41400482141a40140a82103541904481a41540a40480a827464c1a804c0),
    (128,0x1409403016c58c55c23005874c44444025c12c45c01018833491861003440c22024004434c388230a2010c12005818810c08805806424c24060814412c24400806404c15017055000403418013402c06c08005859c11843861c19c01c0684804),
    (128,0x9446811846805c1700a819025c0282a804091c19015869001c0280183542340ac1502ac01445414055407c14c95014817c04805006469413ca1812439403831802056405c43039436c22428823827411c66872417402408813806c0204880941)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s1_15361 : SmallSpan 1 bad1 15361 258 :=
  small_rounds_sound (xs := [(128,0x3465817805802428026801027472864818012418004801002406853824c11c54c03070c23454863816038430c13800c0a43783a842c17c52c0202842081886080a426002019048410412000408406c8709000a409465046825c23c1a823c0),
    (128,0x2c03402845014c05009821c0a476408038823c34059817417c87409808809c46c18026c03c23897841828c39c58014043c11818001803c06062819818c29802807866c83026831048c15835073018c03007824029c11416821409c0401781400),
    (2,0x341)]) (by decide +kernel)
private theorem small1 : SmallSpan 1 bad1 1 15618 :=
  (small_join (small_join (small_join (small_join s1_1 s1_1025) (small_join s1_2049 s1_3073)) (small_join (small_join s1_4097 s1_5121) (small_join s1_6145 s1_7169))) (small_join (small_join (small_join s1_8193 s1_9217) (small_join s1_10241 s1_11265)) (small_join (small_join s1_12289 s1_13313) (small_join s1_14337 s1_15361))))
private def bad2 : List Nat := [2, 5, 10, 14, 21, 22, 30, 37, 42, 50, 58, 61, 73, 77, 78, 93, 94, 105, 106, 109, 130, 142, 165, 166, 186, 197, 210, 213, 217, 238, 253, 281, 298, 301, 310, 322, 337, 345, 370, 394, 409, 442, 462, 466, 478, 514, 517, 538, 553, 554, 613, 669, 730, 742, 757, 777, 814, 862, 886, 898, 901, 994, 1045, 1054, 1081, 1110, 1149, 1210, 1222, 1282, 1290, 1393, 1465, 1582, 1597, 1605, 1645, 1714, 1726, 1933, 2086, 2202, 2290, 2370, 2382, 2446, 2557, 2626, 2710, 3178, 3742, 3781, 3790, 3817, 4282, 4342, 4474, 5026, 5338, 6610, 6745, 7870, 8422, 9262, 9781, 11869, 12433, 13402, 14893, 25582]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_0 : Span 2 25582 2 3 1024 := rounds_sound (xs := [(128,128,0x634901c03493a230938581c52360b0148b515802cda884078920e329030e0a00512c0),
    (128,256,0xda1e734e11c3e83cc0511dc08834336d26615d18431511f34527111d2a6289a7514803652a15d19f06732805b30330737118b04f07300618448483516c8465),
    (128,512,0x1c00e236c06d08ec0654da1039c146709137a6249c032aa009984402324e83621b244ce626163808c23241c31b290899cc0003401445de10a11e22e849687e1),
    (128,512,0xbc1ba01e439f0510f4c292aef0a30a20cccd5522a04949d2307353a0a470e61521115989925933bcb1cc14812406da571d5a31160383ac0686465),
    (128,1024,0x1a117941440b4a2d1700e1514f892d293a92228785f112e853000600c913684fa288004d640c16b8568903067c0c840d454405f4457012881f349c1283),
    (128,1024,0x24d26f841e296aa3123186d6d18894337c0d8d58898033b0116c014467304c00be5171031207ce9c762c1bf090c1e5291001229ac0d0369860554f85f52),
    (128,1024,0x3686961b38a8f04147470c8464734b01a8082015921c4710015881303e64cc08b85de28a97165b4948b079c27b032446c71588780890c7303e0cff00d45db0),
    (128,1024,0x2c7356c2a704b49461740063003d1a110d4ad6159d2b62ccdc883a92d833d045240becdab06388e779e121d26e122b0a256dd66445fb4)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_1024 : Span 2 25582 2 2051 1024 := rounds_sound (xs := [(128,2048,0x21b473805a856d137a54d604bdd83809f046e8c055ea8a28b7d421aed170b600044a321160220f822006f4827840842de0c70cef10de11f4a4adc6e02a12),
    (128,2048,0x562896038c12a88c9109ab18cce418e832b44c621ce901f38b445fcde3986611300f249b5a47f318071ec06f096e11b80ca48c5284216c007e85ed83f03),
    (128,2048,0x26088a160a6e520c99824a27ce93a454d0cea6a4e0adc260aa8c357a2face15a3bd137e0d301cb0cad11b4276c255109f08ce6852e10a977022861c59279a2e1),
    (128,2048,0x29e91a03aee06244f6b1c032e8847100510f836e670e029a927b0a92d2a004c911476a8079cc1624b731b425545040058843a4c302b74a478),
    (128,2048,0x118b0fd2762578894c055c08aa4af464692952aa241c464b1573063cd36001f0867381c32758c48dcf36ba446cd3c8a74847c47b10030c9b0),
    (128,2048,0x264201b0226981027f10c91d9800bc2cc94a8036243a0e89081c354871ec1152a7e22d813c01170a581fe1fb5fa413302c52f98a2e196f076618c021a8e643),
    (128,2048,0x761f584b0c59112890c100c6a56f0f30918a577cc32111f2bbb060a349d278045a5a191930f439e0d2bb2384c0d491e218b4b8ac1dc1d044),
    (128,2048,0x7de5ccc236845d14d11cdc2d2ccd30c6c02de10900d204a6984dc0f01050b5f7d2254187ba954f04724f544bb50a0090c3178586057a62081da087e040)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_2048 : Span 2 25582 2 4099 1024 := rounds_sound (xs := [(128,4096,0x39f43ef0042206407ba254915c80220000ea4e9a196667b002662a2244c757c0057031333ef027a2808814c047260a443bc361031df01b030e3061f0),
    (128,4096,0x53338d8441924e652c738c610ac02977027012400021056185b414830e0028f00bf374116400166202803bb00c3050a205406373191265611021),
    (128,4096,0x301532c03a436151612244c01f448f0308c46aa173e20bf349b07d2538b35e003d300b690ad10a883e124d915a160db47fd579517c830f92),
    (128,4096,0x8a5179805b111d7333801e62787028d111b34933884743036e924f0010878a708604280003078240638013b07d62541298470ba275e211110ef476a1244018e130833b12),
    (128,4096,0x3a8319f08fc00780421587403e610291226208a29cb034a62eb3351501227ce11aa155e20f333dda2e3041001ec3),
    (128,4096,0x7b831873035184124abc542257129b70a4d1966123e598118f74628355c3a0d18e034c1577d582008143247326b02344087049f3a6a17cc887f057e65e21),
    (128,4096,0x4a19bd7a3939b8381ef9a7489e0b3370c9f90f2eea31f07cb03d308e3022c3609226b025876d842a51a1b0338050d12e3012c029a116e16cc465e2a9a501c3740361e14ca127a2a640),
    (128,4096,0x75309d129f0068806d22512185444a52092634e1971101f3acc080087bf314e50e911f40a0788ab095a507000f2136002f923e80)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_3072 : Span 2 25582 2 6147 1024 := rounds_sound (xs := [(128,4096,0x2340a91204b466b76103c444042114b3424005b372a224d59351ad56304062221030a1304692ada1b2d148616e3814c005924252981130d24e6586d1196221e15838),
    (128,4096,0x443726b0c37016745412c930b98816d281e109f010a20904c1e122430a7060e916f0abc31812af66abd231220912),
    (128,4096,0x7715ab223eb394e1c8d11ae2ac47b01150a2a0f069835e335459630087c3bfe26e042355027005440ea593926d3058d1cee515515d9966e632e218a5bc035200),
    (128,4096,0x5eb0cfc02ae1c2f445342ac0760c840426b0310079a269e5b4f0abd239c072a2a4d188513bd1d761533398e2d4f042039bd122000656),
    (128,4096,0x37115cb329228c529f1255c0bf95cbc48680d87305c3c7f0a4f058c08fa1aea5703065a104e1cf51d62d95b0c070cb5214c3),
    (128,4096,0xed43d744ece2a7b39880d0d15e21c2f456b349d1348412489ae1e3740d9977b03da1b4d264e230c4a9d546110762d5436319e1c41b518e668ec06643da9123703a70),
    (128,4096,0x27804b203e582f3151d6a4b117c04ad85a109d9174b8032049690490c7183a08ddd987c936dbb7a076b8239351c92f5ad2e8c09c214b005061b973),
    (128,4096,0x6d309b1112b4cae2a2f0a6b3348016c0c615a62193629d96ab2102611f038691e0d13db0b7d2f7807cb4cf25db918fc0b551)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_4096 : Span 2 25582 2 8195 1024 := rounds_sound (xs := [(128,4096,0x14626691b8307c6249b037b3096afa0066e18200f891e3c4da70696259655db4cc211800709253d29c730b563543eab047808c40a1a18733a134),
    (128,8192,0x3ae960bbc5c430229149d0b106ba73054a9cc59a1e6181e778d363494ce6cf840832955880d6620c05640301c140c48be110a1b6b452a867c62),
    (128,8192,0xeac80fc9337449122b08025492b9cc3422bd925ca01bbc179065c30876b0f4c181e10a4011f80a80d80e0e6f71759849c1afa25e007599b7d443f861e00),
    (128,8192,0x111106a9017582366a3b02e23c6d1025802b033030c69883bc407306a5088b852f7712000c88bb9a536aa9e1262e0089498524af701ee406e9473c2bfb3),
    (128,8192,0x6aa183b0ce14c16c06d50a6c996aa472f41bc91d8ce02e85c808490a86843de077914e181e79536807c3328c01b8116580b715211a3b3489408537040a903f8882c21474),
    (128,8192,0xd1da05a032f1220ccf362259bc2901714a6b800160201000a2428f089fa01c01347639c03b5a1cecdb2c4984378d8178cc82003040),
    (128,8192,0x1a642743028418cb89506681807770c9688356099156fda0b098940040f01dd2ae0c178a505f349c029c001386d292410b36c48a00e5e214f908d1d19f4b0c65),
    (128,8192,0xec303ae23d4017060b4f090a92a40164c537b00828aaed2180617159910c040172810d914e491ff0009e003515ca0153890ea4fe6a)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_5120 : Span 2 25582 2 10243 1024 := rounds_sound (xs := [(128,8192,0x3b83733126249da45133393909f6947b60d4803a9832f456668eec061021434a0c1712c3922d37e89ee60ee83747827d6a29e6873399a195d45d72b0a34),
    (128,8192,0x3950cd6011592518403fc047c48f124bcccfe49bb0063734cc3c45c13780508332000b8c1ff6e8be10fdc51548f8bc2c658082001f2a9e8d1fae84a52),
    (128,8192,0x8110c7c04dcc11f079d8522848fe6dbb4687091ec127863c635515e13bc447c469b6032617ee02d54545c4739200d09d9947a8124b3),
    (128,8192,0x1028395510d948a7a4088390c923358cee01de230f81f4466fc4f8a1ac401a9446d60cb700f98ff30e03c34a64a322401ca188d54c08028b3),
    (128,8192,0x2a4c234a2321134293a10e26c27030205a2abd02b447df4283d8e6588a420b6140f1188cd15c313d198d999b850da285622ecca1d015724a599),
    (128,8192,0xbf162181a39983907143075240154a72894761a428a71489e00d5b7b3d2d9c12a2e05352232204cc04ec4a483),
    (128,8192,0xef86d2217359b5d00bc0124777ea00ea21818037117a41c6b884286cc1222062e9998dac4c442068d421251002d8328783060d97a2e903355a571895242ae52),
    (128,8192,0xe52222e15d421aa84cc242d26a3401a554602a2652244b44645838073f031d2d6e852ecab1513e10b4bc0cf60aea595b52050c1bc247b00b785170ca92c31d1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_6144 : Span 2 25582 2 12291 1024 := rounds_sound (xs := [(128,8192,0x41d0b3b0cb88e8f7482a8bfb890322182d8454dc588aee181c3920018c87020067f325b130b56de0046e21c619be009643093378399c92e9fe10f73),
    (128,8192,0x9c2432789fb066d338db298100b886825abc400c9ed07001fd2819860384a2806a21437350794cc4420034d0025a8a51192a65078b59e5898880225),
    (128,8192,0x108a215f09e50184678391ad18279c1cca4e1215480308106ee6a592b9c04dec0436887837ef98b0c31f861643962017c44a50971e14d0a8f08569815270),
    (128,8192,0x29fe0fba18bc8bdb4978a48a7015218d4ccc560cb77c0801094868c46bf82e08aa0ce2c24b7037b4000ec2970e5b2121c25c08a9f2af973),
    (128,8192,0x294209059de44f4f014c002645e2a2a9d1c14928b898f1025d243b0cf90275864c5d79a01d44844425140015281c465966af62),
    (128,8192,0xd5e01620f128006f383b4c8b5a2b42ba214348a31852d4577923b5087489fc084c2d1382303c01b809be2bb784efc0490122f0b8c1993aab1601be1),
    (128,8192,0x3c3c0dde9ac0775888c9840080f4800c513a8c30306774822e187a0d68e0a2f038384c6674e90c3926daacc884de4252b3b121c06cf59069c21),
    (128,8192,0x76659388ad8889a60aad1dd40690ccf6e0bf11d6638f4c183808d613114ad0a6b968db846a50cba00ab91a243)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_7168 : Span 2 25582 2 14339 1024 := rounds_sound (xs := [(128,8192,0xb9a5202462fc0f4ee673891f1412e02142796660095d7443bc4e97015f9a92c2cba456300d01a5c0d2b0715871ce90efd33d2334d12070ca34949bbbc65),
    (128,8192,0x12880c4b1661c175e6a1a1c59b86d45c845c6f0c6e0646c12c005819057125a977f22ac11180a902d26b011be6a041d53c2dbe8ea627308dc6123001a5a1),
    (128,8192,0x1fa1e08020d873fa26561e7f9f3ec0c424f144e4c204dcc864b479292d865844ea2d746179f32d3c35b878621d6798d30191669d11),
    (128,8192,0x1ca45e8c5c8e20f00568676d61a4a563912b0008ce10ef40ed846d9457a363e5c6e90fb69d7e13591068cb43ce7dc2f4f0d2982b4ce940852110f781224507a4b011),
    (128,8192,0xa9d14f445f9884d61be34c5e8beb0229e6c3f4b9d325e8814425616b70b36bcf4e6768b311e020d99af52a1440a60415029ef01737),
    (128,8192,0x26c460f8171e1718067709fe39d0e8612e615ca027ce388c2d9301f48f06591b098f436ed095f87aa60890426ed1c60ef2ee76a1cc91348cfc3240511),
    (128,8192,0xfd74c4a8aa6c20ac2779145c1a21488fe793e1107993c98022326f0f1d33a003a4adca5633218dd0230abeab30be0687851366fd40dff8478c1a0668412),
    (128,8192,0x676847c001b80f508e53222332935140b17798b54c34df796d0a0a88b64391f36279ad549db66b251c9407b6985b5dc4e6)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_2_8192 : Span 2 25582 2 16387 852 := rounds_sound (xs := [(128,8192,0xdd12c960b8225e3d30017320901f1603b345ee626802f367f804e8fa1184a71228d2663e8e98d2be61170043aadd699c0860e80),
    (128,16384,0x6ac447b430f7ccd512572d1bf3081b5820e20f70ca90062b0ca86a649c0906540a64c0841830d12d16fe1d81000438818000070c6580),
    (128,16384,0xb82270eccb16254d0c756163f88fed169ec1cab07055607e1268850e0068c99713434bc1df3327388dee15e044a6a141045564316c99e5111db449bc0),
    (128,16384,0x1ffc32f50e12e5252d0551286b983cd64a389ca40365d00df30c6896e304c446184018348e2113308488152235476b003bc0591258addd3621100d5021),
    (128,16384,0x166e96d9c102d23250122115bcc130b01ed4418914de549322571899c1112589d76a841c17ee1302cc307004f880d6219585ea112290c26b03fa457052),
    (128,16384,0x7f002dbd0829581a84984314b861bb06164507f3109002e11879d203473f6857104232215447623106a521234a256e69984a4f07dbc01f03),
    (84,8192,0x74b0f54a279925ae1a83c3752431339888d0ce007812c00d98263288be23891248cac0b101a104a00)]) (by decide +kernel)
private theorem h2_2 : ∀ r ∈ [2], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 2 3 9044 from (span_join (span_join (span_join r2_2_0 r2_2_1024) (span_join r2_2_2048 r2_2_3072)) (span_join (span_join r2_2_4096 r2_2_5120) (span_join r2_2_6144 (span_join r2_2_7168 r2_2_8192))))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_5_0 : Span 2 25582 5 3 1024 := rounds_sound (xs := [(128,256,0x4e5ab2950a210105520a76617922453210b01524704b48727c55291301521303e13d01053322903d01583854d41d00103320c11f0),
    (128,512,0x2ba06e39c0b74a2f0ab26e199848e1550698488e62c3b0122ad415ecaa10da34c02612a134a25406021a52c83441f241f061a13c10600c165097c930297005813c87a0643),
    (128,1024,0xb5055416905248f9260961547a8d25a11c20905a84c613b946d06dc118307415f27cc80f22e945f431c10f06449af02ac9190179469228841d03184650578c8300cc83b0),
    (128,1024,0x7040aa773408b0b8c0d41898c2a503d06433ec034170c0f1052c0d85578cfb257c9cc307c2770280de4578d0d10a4e1670324898113c08129ac10d08d58b30),
    (128,1024,0x2961a543a124fc30105d95fa33248d1057422706dc35414e9d3c5e14af90ac04d309c1537066435321e411812e96892554030189c24329248f54b750152),
    (128,2048,0xc58ce090ee10b4f1a400e82bd277026641c23b032168230d1f3923217e204fc12d0c4e143a02914d28028b06640ec1112986181c2bd15aba25705f86371db8812d2),
    (128,2048,0xcece60cc90a8102e468e42700b2b03fa144ca07801d00b02e770bd8289071c6e0c87d82090160b01c1e9930d01d6538042f1801033e88351c3d351279643c4087846a7),
    (128,2048,0x49d02f944a1b660cd0d81c1ca953e12940053c721052108a693841904fc3684065096904ee0e405c7826b049836a49b283ec551e826052608bf0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_5_1024 : Span 2 25582 5 2051 1024 := rounds_sound (xs := [(128,2048,0x2e3021a065960c86e905020648434a297a92657442578538300420cca121c1b038603249d02a4d0018225c1ef81183238b9042c61a28139a020c2121af90),
    (128,2048,0x2c5014424c48950a321aa072940a2a3710bce12c8760939833220a60ea40eb4734a5019da380590894318411d8249407a0df254494b1006e868c1d50e670),
    (128,4096,0xa543fd069b0552155100b5019124ab2155015504bc184f441036205132500a301522b303290230367c33c102a5a046355215510228108b07250637a36504af047a54243),
    (128,4096,0x350123a11b70587289905ab280230a2149d07b3263414e102be103b07ed00aa317231812883077b4185046a37dc14a505f9063163e72365029f00f18),
    (128,4096,0x30b044652f693d656d5201f0092520450d4195f04a122d121a5080b0134554503f6571c30c9229508ad050f4072588e15c9022630650740389874c05),
    (128,4096,0x28c1ae70325468f21a5035233ad092fc9890259047c150a127056b0140e146903b8144b200b051505bf023b061a59ab4a41408a51ef287a3817015a517e9a1964645),
    (128,4096,0x5902185bc301f325ab0065062c3a5b01912457097e75e7076e137f413f039702930aa1299b03490173255214e854af05e816be560d06b90334321d0),
    (128,4096,0x2168328d05f192682e88476a078848fb1e5846b0d9a862609db1a438284814490b84c9c19ee08aa81aa09b7953784d3934a2c7983b6808c831119fb90510c760ff)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_5_2048 : Span 2 25582 5 4099 1024 := rounds_sound (xs := [(128,4096,0x5db08e7269b093016910a603a26119105a1858214c522890cb015b034bc13e232b76cc702b0140f07ad255a34f70649083e39c5069b0513296c13032),
    (128,4096,0xc613d308ad2d492be4530b0aab00fb28765ae167b10871093d6aaf28518b71009729d703c2188693fb055a3c2f038f05b301ce1761099322ec5),
    (128,4096,0x75a58a413490b8f08290dea1df304190a292d781dea13983097067d02f1a74f055a3d2f4c5a1316133432390303277a747c17f1a13f03df0),
    (128,4096,0x8be17f709ab499109a72b4f41df0f2e32ad42c580a0344a17ad2b543655015f232033a1028b29e3000b056e3e0f0b161ac0157702c507f616445bfe13832abd01eb03992),
    (128,4096,0x1d1468f83a21c9e39250c7e1e41021d0d0a17250c890f0b04f0355f65d7689a56410d5d057839ec3cda39e3000f4),
    (128,8192,0x38484ccc233503118025c0d4a4ff0104090c7c849a036f2145903e48b6829d3e3b00a8d8e14c233d01982b25411e60aca17129106c01060222558b09d104450235b0),
    (128,8192,0x412411bc63cb037829ba4096a496a31fd8313c9cfc47d5a1311b065383a0d8762430b276b0a07c906a09b543f68244413ae01cc381680a7c173428fd209b81de947060e6b07ed4baad8c8020225),
    (128,8192,0x8324573251a08ca4138a0bb902e5d034404764fbe186d293fc082a809b400f83e804ac643b6344b09ec412e6051948010af08c32428521)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_5_3072 : Span 2 25582 5 6147 1024 := rounds_sound (xs := [(128,8192,0xa3d059181d8062ea0a2610c881e8d0f6203b8125283e54264349b907de92edc136a8095256fa4651c75a047c196f08e60d17e0725074d817a04ab46e5c52df8275c034d63163),
    (128,8192,0x232c137204cd265a0a5b042ba13c4190f0d11c0060247f040119169495e096ba9793bd18412a069104ec9439d19ca42890),
    (128,8192,0x8d008f9849782e0e12c13a87c127acb0f085b80c34153e00e146ee952e5880e0b2e13bf8247d100831a704cd833ce020c2db501ef399f401ba528f032e91f6c14c064721),
    (128,8192,0x6b48994adb701522a64404ae157c7a3c194cc0d0060f5438e1be7c8b9cb3b103b1810b4087ad25e1009811005e1031bd01af0d25427e0adb70),
    (128,8192,0x13eb090690664124832cf47e882fa409746dd30428825d60a160030186a802bd9950eec30985c2f78679e065521aa09a8c0d3e88eb4),
    (128,8192,0x10eb07628506d90ba054817bea5be40b5e88c923260ad740e88ec59037128614259834fb007628fc4106a04e101fbb0fe529ea92b41537808a06bd20c941a9f08f4c084c26fd0),
    (128,8192,0x57321b885f11593c692d287984eec8144222704e284538d59205c9019a82a215b92052d26d580ac06a3206c8301d829515d6a8a5b01460b0e8dd9c63305),
    (128,8192,0x13813f21afbd96d066b908f4a30b1527a410941a7b2444187610ce12cf83904135e543307a89368c1fbc2fdd02d080e0841782a450)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_5_4096 : Span 2 25582 5 8195 1024 := rounds_sound (xs := [(128,8192,0xb1b2880d8160a1a502270b748711209b2915e84cdc231470fd01e986118d3ce8834106880c0c95b0b44702aea52cca45cafdd002382f907faa9d039c27090),
    (128,8192,0x2c5851ba1acb0bd680b3c13ee1793601a0ac0c2afa164e3638b06bc0ca8f343081f8151417f4a3b146f50e6a40408ab350a08b194c0894378d0),
    (128,8192,0x15291480a5414b605de11ad827c5213ca5a3a9eb2bed42210798216c71c3fc2ace56772d40a0e60ec3c26af0ce982b8581a2078b074d092f05754663f2),
    (128,8192,0x28904473f00c98a8b22b05f081834075a0ae2570785f9c352244cf00461b274a89e5b803c7a807a8ed142326358185758c9c0211902070b9f8dade0b841),
    (128,8192,0x89f183286bb696e50a551befc291a198a12ee85a70470833e237d082c6a4a4e082f6da781138495e091ba8756d558608ac76d0d470f144322a088d0024293ae08942fbda),
    (128,8192,0xcc7038e9115c1f6608be1a4a8494c0b020a2a11b393304960357e920a6a60640c586e5721fbb45dc835e0ac90c1ea28540af063de7),
    (128,8192,0x95e15c234a684b741a0ec06508d6a3f98ee2468fa114ca5a08521028150d27a72b61cd601fa34322909848c56a0f44b51aaa40dbe0776319580ed8e010bcab0),
    (128,8192,0x164321bd1dc54243e149f0a9891630c85e465e308c81c5d354a129a1697a34c15cae097d205108b3c0e7030e105ea91abc0b8a912e1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_5_5120 : Span 2 25582 5 10243 599 := rounds_sound (xs := [(128,8192,0x16c16ccb80b5594ee40ff202a9528403ac34cd48259442854620e41038ba2d7c30aa1ed0186a8298c1d9295503fa580554141176d81bc2914241390a9612),
    (128,8192,0x41c900a0d06a19ab008a28b8855dca95b404a90710470a4a9f00641caacaeb64b521452b55e87cca0d0102168721862216dd05e0184fdc0a1209025),
    (128,8192,0x1fb341048272947c6d2010a4f82c3c0c3caeb01104859e063506d7900af92d50d42a12d5285b80c99418e07fd4f5ca331c099e0bfa5),
    (128,16384,0x26485fff032748d48302950cbb0070c211f037cc080c33ca411772176c18a674d04862304afc1eb3042c961ac37580c7610468d00c705d0d0a0b8),
    (87,16384,0x5a10746ca1f0142bc9b1d00460d343011541dc4721c4090704074a140132304a2833298430b0)]) (by decide +kernel)
private theorem h2_5 : ∀ r ∈ [5], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 5 3 5719 from (span_join (span_join r2_5_0 (span_join r2_5_1024 r2_5_2048)) (span_join r2_5_3072 (span_join r2_5_4096 r2_5_5120)))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_10_0 : Span 2 25582 10 3 1024 := rounds_sound (xs := [(128,256,0x51924829192a2f3838a78bb3a7950a6321bb111a925d8bf88214e83b3a923e09413c0b090f8504f16411271026d75f14905232231140713412231813a0),
    (128,512,0x1b84481c993204083513433da92c02d6382a1e04962ca0ba81591465c4146bc7c6c0a7f16503a04ecf1e40609c51fcf7541299e90f032b147230c46e43d436b9f04c209a7),
    (128,1024,0xa97c1c63e8599ec8a9b342f18a047c14b0476761d583190c67d30bea68507c97b12104bb57750253a9c485040ca47579c59c1035d301985d87577c45a756c55102980357),
    (128,1024,0x23aef53125320151c77673b505c1f305a41b8517543291420619f914088f9a3b2046b160c42a40952a722ec47058d4f914e093341d015a81bac41411308494),
    (128,2048,0xafae62c5cd003941d03474c958851726025ec5f41220260a9450519019c179827cc589b070d95623a046e0b8813ce31ec53718a6719ce7241f89b7c60bc43dc40bc71),
    (128,2048,0x9449a7c4968018120c06405f18c4d4c5c973c54aa4ae4b31b05ea9608bb14dc7834879b015f0401c43e0c16745cf408d6bb44e481021990fb1cab25a0211ac6518a32),
    (128,2048,0x442324e26505e08ff3e64e2071723df230e4c4c54d89db1852e77c421ca781bcc6fb0570a1e71478212075f002b525c865c6c2a5bf2412e0dca8d8d2f11d0b6f0a24497b1),
    (128,4096,0x12b17d5759240f1028c164f262e07bb138a74cb12f508681549706418145177171e4175775e420e004b123244c9710d73881513168855b022bc25b933071)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_10_1024 : Span 2 25582 10 2051 1024 := rounds_sound (xs := [(128,4096,0x41c0a2d1a75032c0a280a2701c12098bce58bff8cb9b0369c6123802a3628bf20ec489b1a270290a2810ff5b97028204f15cf10d410b57271838ba27d32e6024310160),
    (128,4096,0x8d100f57a9949a947c319fd365811d208863767182f100c10c5426853ec11f6320826d3144c10a60247270f51bf161607b415350376409314fd42e14324122814624),
    (128,4096,0x25ec4f3c452d609c4724103c83dd8e68044045687fdea142b18f988c211babb4f890280038b6522af10f4e1718d4442319fd331405f17420664272a7a84169c18b3134647641),
    (128,4096,0xc0bdeec2658b75ccaf229a840a155d8dd7396409be0ab016f0d6317b1bdd005e78145aa641f6301411b104c6317e052a4528119011ed7493a1213a1a4),
    (128,4096,0xd1312a71b4a3d1e03881b16482321db14bd771a726b2250e93a416945e31df7103e4c1f281f175f19ea4894a3a176d31903107c1c781022c38813cd0),
    (128,4096,0x46884e2088499e215d98cec0ef4a0920815272c81b4099a0860bc3e08920d9636a299dc08830ff7ae048a31271877171c1b5318fb1c0d300d4889761a401b1ab7238b1),
    (128,8192,0xa34e709433f940918fae21ab6707012890e648a0f139213fdc4e3c0e5b13458bd5c55026dc603ab3849c535627ab24e121abe5b6e45e57352a19f086eaef253),
    (128,8192,0x14961990a0de290421cd1ae8f5238212fa791898fc603c8b3a7281199608258223ec77921169c5fd893425920a70c581a62ef20980af1504714b8c51653b00520cc04ab2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_10_2048 : Span 2 25582 10 4099 1024 := rounds_sound (xs := [(128,8192,0x20083099733083bf5107024f3115ca1a7c40eceb98257c9973c43ea8f5e34373a8c9ccb027ab24b081cab01e20c9a06c8a34105972831d47cf89480574266514),
    (128,8192,0x7d938f8c448203657951d100c57484d3627e31317812001c66a6250c195c29eb81ca62ab102f1d1bbc524a076410e792e54df5a870c24b3892b284e4895e7),
    (128,8192,0x9681495152027ca71aeb882359d02376417f01bd1985ce7e105e70146c5dcc66c764e393ea4cf5cf22237f100235d5ae2d8a706cc4cf0a23630d86),
    (128,8192,0xc00119d39ed50be82d48130809385ddd83312065ea1b65c839b19411af24afc4f0facd717989b8d412984cb8a6420cb5046303522399c09e5806804bc740425f14b20a89c41112b385),
    (128,8192,0x2a90554416931a2e099aa22648460134138d3095da04fb1713000a080f8304ca29f21ffc568c899d49d009c0c46de36424),
    (128,8192,0x12ac6c5a868a72109beb05d012bb315138862c47ac947a42c20d621927a778640ed89fc196a62d314a0bacd4c6b962acc644dcaf390b1823ec193a0dd41523833f94),
    (128,8192,0x4b6a3094d8aa8a2a00b4a319530740182491cb9c35e7e026d5723a83b5288d8c44c11938953405903069404d3a0509b026c0311e389705107cf63f1bf055d890ec831d240433897c5b14f85e4),
    (128,8192,0xeec12040be805f3a118c10e13978c51364fb51fef84178083479d24a14fb227ca30e9d4bce1b17a35899c09cd82aed0a1d88239181e23881)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_10_3072 : Span 2 25582 10 6147 972 := rounds_sound (xs := [(128,8192,0xce78bfdc5d78a42a029c16b1042562854a6173edcc550820af2d458a3ec4ed6306903580bbb05d1e2dc578873cded56e84be32a0a7f13ad1cf2c68b82b5c53459686927c830be4),
    (128,8192,0x1de168403cd82a08804792998269f176b8ca2c525628a57438a3cd076e6391b119c0a78a026c62f940add18a5080485481),
    (128,8192,0x1c282ac9d0a65c6f18a2162a067129247112b0125519b4f17db7ec805d500f0241a7a9f2178c4a8635ab17f78cb10676ec36720b78ca7c492cf68c16fc8628c554482957),
    (128,8192,0x398d0d863620c66f677829490e200a7104134fdbc19878f2b8240823c42df20c12a6873b0583825057bc521242b5162d601386bf4f9d0dc10631),
    (128,8192,0x193e45fc31b4c7614794859ab9090c415e3417a5100845c7ac47d4e4858bdf804806b7f50c9788c15d4ea9a77164123ddb081e52f41),
    (128,8192,0x84a294085d42d4a0228dd1588acd52963d7758afb52a8f6aa890d07823095812249c9a48cc0b06421063a0b1b4d898ac56b638f2476d025f5c9c829becc849e57c72cc94260),
    (128,16384,0x1dda0148c8b8c52b54226c60da5db7902e90903816bd5202245fb91230a4fa8147014fc5d1dc11545151f12a99c9c8163404edc1029802d6463f50400161d918814),
    (76,8192,0x282f47cb135f0669c5a5838a814431d0593aec92a392f9022cc681046601)]) (by decide +kernel)
private theorem h2_10 : ∀ r ∈ [10], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 10 3 4044 from (span_join (span_join r2_10_0 r2_10_1024) (span_join r2_10_2048 r2_10_3072))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_14_0 : Span 2 25582 14 3 1024 := rounds_sound (xs := [(128,256,0xf907b6a606f11b5b31c31910e82f60214f909428a0e82141901541550c609284a85102c12e04102c15501903c14b25b51a01c21421540751a02c10501602c1),
    (128,1024,0x5904054260a5f238045f67f914e0608171021c55e40551801778141423406f1598032030c5d321a80e502440c8118916411c80be004145413a407901c502312608e9008c43f10bc8360),
    (128,1024,0xa60b7c4e82778166072081d00d818016f93714bcc49509340c81bcc68411a814f18ac4154c3c5a411b805d063c48015b826711a8252474803815051a5006818316942742),
    (128,2048,0x87c829c9c2809e0460a59800484c8140c8dd819610f202be424065b02ba48503280a14096d020e27481e080e20382029ca17889c1636274c8e02952081c04540df22350),
    (128,2048,0x12b8007212582cc141cae701f022ee2ae927a85c71af204d401608e2046a0d1c590096902aa01a8115882e06ca87682020bbf107829380ab90a85098aa30a04850f1),
    (128,2048,0x32c4b1b267115a01b40c00ad015dc89a5e1c0a68574a136d87483b011202a6808b921100902d1c4d28200205c08f0853042f12d2137c99520d0281c02b40b213fb1),
    (128,4096,0x31b1021447e00be07f9058e005d083203f75335086e031206cd047e002c17c2068a02df1087137e42085179c0bc14af542f17f9009e070720e01732701415b904ae0433512586360),
    (128,4096,0x2c017d8528411de022b1257542f145d050d42c5006461a5043680c311cb106a088d43b5009c1376019c2507259105ce048c13fb11c906ac54ae08f854ae0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_14_1024 : Span 2 25582 14 2051 1024 := rounds_sound (xs := [(128,4096,0x3d8137722890af10169078d075d002c129a0821734204b3131b1139053d099b146c20c60950180502b7151311b454ae05576642860f1a2e02f313cf19f9491454d28),
    (128,4096,0x58f516608f5095a41be428412d01346070f2b2601c50b6021c9071a481020e907bc255b159f6c2b203c131901b465260335067203f972f504ac1ae823dd034819141),
    (128,4096,0x48c14d906ed09310b020c8c270906b10cf6487c18ad067353b715ce073d4855088f5a3c6d9104c245605325878ab6a90d5d0d9c22b71831776a04ae0ba7611713c108031),
    (128,4096,0x62148ab119f602e0edd0c94570f27e2056013b904485f2107a8284e4120e11c19510c4419b64eeb549608b608190a3501f9050314ed01d204f060e20),
    (128,8192,0x125e234d00a033d8c93be4cc207fe8258052da07c600b5019f189a8c89a72bc83e9804ec8cce08139008c5180285103ae81c8c97b20024217a0aee050eea0790),
    (128,8192,0x10c105fa8362806ec03bf2442803680df6c34029099069096c40438181588fec45ae509f20499120c5492008a45d4095c8163c006f13e10152c5c728411024c08d9400f206e31),
    (128,8192,0x227c0bd9006eb9e340eb9249d4675000b80258a7790393aafd41660c5e9043988a8a02d212cd0230a1fb706402d3a019dcac081b5a85ce004d91d740d5202110),
    (128,8192,0x4b680b5912a02b7426f40ccc08a50247416ad0500c4dfc89f100790333816f824d907260c31d92ce46d682a588ad09844012351dc11ac425e8483200061228801c400210)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_14_2048 : Span 2 25582 14 4099 1024 := rounds_sound (xs := [(128,8192,0xaa825ca7177005a40b5569b608d905490a9b0276f50e20b1fc8fc40e2240ef013a80680492e0187aa925daac0e59045682ca41bae41c2038a1244d4c3026e31),
    (128,8192,0x2a85d451de64c1e70438d8b812da09bd035c119d50af826a90498152c1483288b6877b009b87f84f5c7b20ae81053056bd68f206e205100d26d987a133a7),
    (128,8192,0x4398add0ada022a203be10e5807602054147a8326049fc13de02e1018804c1a00901b36a0f542c5e2f3242948293c44da12981a660a0ec97d406964),
    (128,8192,0xf0c06a54b0e0d4141b3e57817c18857990b6a01be444fb47a0603b029a0437031c528ac07d60aafaa6852bc212a17271040e404ce2a6a40e900e106d9856f02081a9110a41a02181),
    (128,8192,0x2e7523c82f4f2b6a0ac808012016e014f8a9004b921290268282cfd8ff219eb1236a526d93362014110d8b0d8079c198c1),
    (128,8192,0x5d6caa2c18450d01009fc40ba08bb1df2096152280234601ce807242cda103500f0326ac4e70326908d188f2043482d1f17758e3e40d483aed47319442d41304aeb1),
    (128,8192,0x4cf8ecd8110a0dac11ea096e411b404381e058911093ea031b1213a9f58197a8332b1d082fd40b56209e07e721fe429162ba81a0faaec80448a2d72c89430880098a8fa0b0e0cfc431464cb01),
    (128,8192,0xb8c06bf22c90084d636c05ad07382b324301c0dbe0eaa8413431f20bf50c9792ca81524eb9f176283e216d302d0504b121c3183c211260)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_14_3072 : Span 2 25582 14 6147 346 := rounds_sound (xs := [(128,8192,0xc3a0524a1b8c4b6833af14a80ae750bcc159e88bf03f818f4045650d808516098ca00910d010219c57a40001092da809c6856231e45422c4cc67aa1afc2e058a9e507940da32),
    (128,16384,0x1e78515f05a7d03d51589541d6c450605095c50f179b405ff11ad080b3117d6e0c3226f057197024405cc1524807f9082ec5b6a0),
    (90,8192,0x3ecc83462663198f030dc93e21f9604e791b906d0044b6051300d681bd2eab20240845d1a06415935bd2a4d1c595e45ab1)]) (by decide +kernel)
private theorem h2_14 : ∀ r ∈ [14], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 14 3 3418 from (span_join (span_join r2_14_0 r2_14_1024) (span_join r2_14_2048 r2_14_3072))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_21_0 : Span 2 25582 21 3 1024 := rounds_sound (xs := [(128,512,0xa045647142c08c95124292aaa2c8428ad4136c4a86482b212c0a785a2828110092483243a11d08984b020b22490f4708d048283a10809b48e8220101089841a84720d08084524201),
    (128,1024,0x8904a61238569859e1b12a7ca18130484a156c8d0122491923048df24fca1e129c810109857b2669410106844728085d81178420137493d435845520d04a615748612650452143617b2),
    (128,1024,0x9085974010623250d3058238521425c9845274ab12f586cf4fd040b20952f019586ce17b49de13c94f454851fa1a1c87d368410ea709ea29833494cc310091643db127cd0d01),
    (128,2048,0xc7a8238601a3c811be841852b08b2136a47786b00ad415c648084d7c12a116a4b160dda346143c2b5041d919383fb0d550d30ab01478333c84f083452ba433846b0a445),
    (128,2048,0xa4c95d0871a6564b005aa958920f82ef0422082b2094a3b04dda5f8132e844d32b0beb40e8301ea770bbc18002c7c8c20a8d4cd4a06841a0997202245b48a609a52),
    (128,4096,0x8ae160e55bc18e614a8124d26321224137322b0b1d812f3415b281410c1825616672437200416c410b38193223c1098174214f4b65612ba1370104f476f44194616171e13281),
    (128,4096,0x73201013fa101f2211802015592a3f419145fcb0f8106585bc170c1047216f89112950505e140a1067460721fd859014b725bf45bf21e8141b20f74602151a1449456c164d27612),
    (128,4096,0x2ba19da1515271b2aac13d94ca615ba143a183610d412ba145d225615b452b12167856e1bb0133b28c2108b2334b6885374121e13d617641b42157a155d2)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_21_1024 : Span 2 25582 21 2051 1024 := rounds_sound (xs := [(128,4096,0x1fd90fd0d0e08869140902190b6d54c922a08c2094f95e708ca09c10a032859c22d11f94d42c01026182926e0523c19bb270d21df22961440192850bb417b21d652772),
    (128,4096,0x3d8052195e168c171012d7286811274b021227460523c8127415e946ca11fc11e8131d2b021154165b2e121abb26621e7d2722509e11281a0d270f416780c5206b4),
    (128,8192,0x6a01740085a842ff03d612770b1f058f4304852d5c3c204650210610c7584a89fb6d517f8214c1285901e503f820e540a1932cc9594240a11160bd004556417810c8c0be053de82118),
    (128,8192,0x2cf401594545027e42ce18019162841f6457b222dd332052da843f408008b250316422010ef9335c804c2328109209f54a781ad1e9e4c8810e1905e0551643732),
    (128,8192,0x1fa4d24149294511476c22412461c46305dfc258187d309a6c869433181456c4eb858942a8a14e5a0d548130200b24930c1606146476f21fd0ad586654a7e45),
    (128,8192,0x56c184408ee491f2834a12f3a514d089e541d243e9205caaa0281b25950d39c906c332810d308196193c23a452f3a20548daf4d54195f0aad1671434bc153b0b4fc8f528d2d2),
    (128,8192,0x26928202108c917fd2bacaa90132b0d93054c64829275ba249844942b412a32925b504eb479d2117954d051ba54bc1403096484b30267341a608c349c8280281),
    (128,8192,0x2c80861c91f2943b212b08184868c295c1af1086c48ce685e417390b16d27824f5983c70972063cc26a4525ea00806f924bb7233995350442a432810da087b86fd42dc41)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_21_2048 : Span 2 25582 21 4099 742 := rounds_sound (xs := [(128,8192,0x22282a8413ee0e9a495165aed4014948a49d4a4073201596788482c308e1c950814d014e81ca112fa026056e25916114da676c909a4d672b622cdb043b649885),
    (128,8192,0xbb012965f3f4b64429bb229195af869b71a061c59a0ef0405280a6109409b5c8a2a4ca742c82c51d17f8256c107893ef0486e4e2d2695c3d885bfa40b52),
    (128,8192,0xb2192c0858dc275e11a36d85482c0244e5cc0c64de901ca5ad80830800876ef01b12d3d96ae86a343898108e08340541a49fe1b380ceb850282a9d2),
    (128,8192,0x17a9a752109b0a374859255c81c86909084ab249cb2753901e60a403a9812c7c6da043acba2da4700bda855da456f432b0b9c85e3a977219190be2c90282afd449c28f434cc422f01),
    (128,16384,0xbd50907030600a542868528ddc2a1d9143643cd5417a5d14325074041fd47b684aa920e3c818416038422d20d569be3428ad0ba81),
    (102,16384,0x345c3e242908c0d3a834794384227e091c0221b91c3c272209b6e40aac07ac274f0a2a9a242c073024dd936fe4ed3925e3020690f133c8ea7a51648c3413d30471b2)]) (by decide +kernel)
private theorem h2_21 : ∀ r ∈ [21], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 21 3 2790 from (span_join r2_21_0 (span_join r2_21_1024 r2_21_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_22_0 : Span 2 25582 22 3 1024 := rounds_sound (xs := [(128,512,0xcb0a779e22d384b981c0ec4c841e889d0686e04270b885268d510b0ac1dd68f111b819e01a43d12b08044c887a13e010d04225831289f1c0e65831b80d109ee42110886682d22b3),
    (128,1024,0xa1c8e18684e21391e7a20544d383f444c72784ca10845d049a0ce2160d1db741a63b34b589917f0c370874a3834b4a42108d0c6123a8df72d85540094532131c0011132d35a23102e6),
    (128,2048,0x1308b2c1c4d163059e8610dd9088e189071d586e8a1ea1e888144d29310711a26dc17c22c884ac2b2119623574518673006413f2e5497ccba884c733ee65855ce9f3411a234cc1e8abf3),
    (128,2048,0x1fa23899f8389e12f88f40e80238da52a31d86630bff73b695d84b30b2f436c2b44a9f0a8d199e6fa009e3bc704dcd3a856d13ad1536697019d09fb4243cd14523b93c3),
    (128,2048,0x90dc999f4b40e0912856d17d29de22e089cd334c74e323d101eb72434ac430aa1399ab01aa2c91324908b0c93d57c054949915242d78756185e2b3e89c64e4b2091),
    (128,4096,0x93431921728472d903433691857416a1734739741f34797733a1841678045c846a2123217ada24475e910df84a886ce16fd27e402ae17f1175a16cd201a155376a441b616670),
    (128,4096,0x7e6993c1031cf044a6b4e5d1ed0c01c100025885a6a873cbf9e03d3dbaf68ad092f9d51aba2058355d19c3404219c2176f77b7459f444831cb44b040f447ff0702a52912ada99519f47),
    (128,4096,0x207696b458589cd8686021544741032842988f95095d993f7b1a4ead4e7059e25ad11dc71ed11c6ab5f32ad2b2d156da8d732907a6510c743f404cc84cea0973)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_22_1024 : Span 2 25582 22 2051 1024 := rounds_sound (xs := [(128,4096,0x16612292bb9193f47fc06c5144ed57432ce22e0b6377b3210e2175b7a19a267722fc4c660583566a369104f70c61be04ac914ea136736d04d4298411853367ad7777),
    (128,4096,0x579e24e05a68dd9852839eda34709b39884d7da93da1df908d42168b50cd366903e054e1b488a9308c3c67420e5a7a8214a8c5e1cc117280ff13c33f517dea2f221008),
    (128,8192,0x9487877a0746980223fa148db9bc44ab6e340086c00e145d0c245736f5b94a585a88e7a187cd06d84ba3207a1761a1bf48920677341cba2c18582e8be923098ff82419181122e80c70),
    (128,8192,0x862115b52068a710917d17388c3e8655427b727e3252452212b84e14246448b4637f45dae8826d17f681f00812319115a819aa857de871ea2f10a5c1cb12307ea),
    (128,8192,0x59018a54421f6c2838978374d27b00afc0a21a39d85970e73f31e7b5182a897810900919b3a17a3ab44aa00db911781cf28a23e2458bc2d2400c10b5a443e68370c),
    (128,8192,0x9ee155f52d345d0b43bb41d68b7686dbc492802570b7fcebd767b1eab2584f0e2ceeccd180f087600edc294ad43d51858a23c22ad29550ceb45ee6950199d290facd41321744),
    (128,8192,0x2ada0db080686cda272430288a79122408529167f0b20a5f8e3fe42083be12b5a5821c88a52a51573baf71c7add5687233128f1114805a405d3085d442e6ede47),
    (128,8192,0xbd45b8009f912830a79490c34a3c7558395b8831b204d1273a08c853280926a9688c43120dc2f912c9ccb6d0e9225be852549e1bab53251cbea4f01253089d2cc597963f4)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_22_2048 : Span 2 25582 22 4099 678 := rounds_sound (xs := [(128,8192,0xaff70ba89e94af9ffed4a22724846109e599137159d174e89adb71da2cd74a663c6484710ee0b0cbc3cb6b6cf06a2e19690930c0df42eb6262f0ca61209bb1800),
    (128,8192,0x157c3374d39038df0da1011cc3bcd912994f63691f1ae39b3b4285affd195f141e1dd0c34f831d1b963e077c2bb303dba2489a20b46f449d7097ad0f60f4621),
    (128,8192,0x1b1a4c2dc34a4ff877e48e3613758188b3b961882447e5424376021c00c37f422e3759fa41345bb0803a2656d2f8df5e42b1daed260e447a468e4a1),
    (128,8192,0xedaa2901a20d01aa2c587246d4f9012a429ed1c3c943844a809c7f75428838115f878661bac8b96d3d169b674590192747b918b0845770e921c79ee1092df567049427414a45790db7),
    (128,16384,0xb90423f10f8b436ad16a870dd981b1136888bb9139d84ec342186848da71a58516d4e0460170517c14fc4727c0ea5a319204ea1),
    (38,8192,0x1243753a8a290116420d741f59eb38436e14784aca3cc85887889221)]) (by decide +kernel)
private theorem h2_22 : ∀ r ∈ [22], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 22 3 2726 from (span_join r2_22_0 (span_join r2_22_1024 r2_22_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_30_0 : Span 2 25582 30 3 1024 := rounds_sound (xs := [(128,512,0xe636196082526e639590e41504a7628114ca6e408219947d9e46f02361464220a4b2119314066a5d02e80b4c06418255904808e48904811814f403680190e400c04722880e08584113),
    (128,1024,0xd6406f2abe59233143546dec9b82798198209c94423f8ce72be825a308193a8796045350d5ee3a5808327b8c1133d60260624125018c9532044cb1333809c201813d0648d493648c2a0),
    (128,2048,0x6742a9427c257c7598e8b01442298c03c9a9acfd361d11d806d92d8216c0bcc82211b582d6462161a83ea390a04641a5410502ca04c4c1518da055c086085b032c555641d085990f85),
    (128,2048,0xd785ea42bd90d5077a7818f8d024827a309a809416db261fd17c9109b2f2c2a13d4dff91a601da00f0848137b2c426114c1c107a31a566fd5a2112903ac6fe405213090),
    (128,4096,0x2572189041dc60203ed352a02ae054f226a00f323a1324505ca3414206e8006012f211f5836357e000c5071083a0615002a3114571f2263251361fb52960632003050ed009f2),
    (128,4096,0x5c519962b041013027a1326815a3311a82a30a4989e99348472134392d42ba09a41909f005899ec1326835d1a80802390409960982393a829e5acb4117b91f43a8309012f20b42),
    (128,4096,0x9866b42cdd0a2f54472c7d0b2455e4296236f609a496bc23232ba504fd33ec2a4c21df22102089090e096238bb214a3a6e32bb613d85c905ab92c902a322b5015f54ad00f530ed0),
    (128,4096,0x27027190e945a6b65dc285b21cd08223a705e3324710e6100cf5ad45516039b208f21923c335e1c66ba02a905cf55ea8a3b24c101b825c1cc5f51442ae39)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_30_1024 : Span 2 25582 30 2051 1024 := rounds_sound (xs := [(128,4096,0xd461ac5116c5346b182f0060ce0ac23c410b07217351018615362f2977993c23502bca0765061424da04cd388a037202d9327c21dd00a82a79001821e980b0293c2),
    (128,8192,0x30c2382816508d3c604427b3046081c5b0a9e031f9091815064621363ac2ec400ba095f21de9ae8095be4c7428671abac944a01e6024611731a1c46489010083ca4076e467e0),
    (128,8192,0x45e998c8258a71c139511857c8e9e474131288ff45f02f4d5656c08a036e81b38da44739e80959050c8f853ca021203e02b319ba4c9584660501391338c55c0eea0147190d404ce4fed3),
    (128,8192,0x1a284c9f984baaac820dc061502a881bd80bf272450a53006e08138457e062faa270906ea09c2afda8f6096004a705a99c80cd560e48b420899296c9b0c6c118),
    (128,8192,0x123507091e0d402fa0ae9053d1c568e0b7234d377f960840856a93c201194e01425c6708608280f8c8865647727a9cdc7824b26ce7281baaeec94d043fe004611f),
    (128,8192,0x26937fb03a2ca48a06b327cc80363aff2045b242d059cd8bf8b7bd025fb1e0d517a688421f3903ed63ca191755a719fa18900b1ea0904828581710c13d000102df8293a121e0),
    (128,8192,0x1066c07a0600326c41cc2043a0913b24d4152407e829855a6ac950a1a4931ae1357084ec675c260d93b3caa00a84b22551e0e1b2ad8eff20b4136180eca14fa8),
    (128,8192,0x428c13583a4261f722868152cb70eac1e85b191710a6584b4e31e880813b9d646928c903503c95d0cddf2ec2126280df8573f579991cdd5e1c7cd60b6e30f8407a200605)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_30_2048 : Span 2 25582 30 4099 286 := rounds_sound (xs := [(128,8192,0x23947209016c2ed14038e5e475fac36258ed34194c269dad8643dbc067d01ae81ef09e7301250985918540472787136a3b1a009f9843e1033e81c6828c040710),
    (128,16384,0x168b2536c8ca50009c8ce051a0f929232cb81da8683e8130b22636021e042c24ef4518c08e0d0244a0f3b204a14d0a005e4c73b554541475316f8dfeb5464c8e135),
    (30,8192,0x297ca1a265a539a502b1085c2658e31e2c90)]) (by decide +kernel)
private theorem h2_30 : ∀ r ∈ [30], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 30 3 2334 from (span_join r2_30_0 (span_join r2_30_1024 r2_30_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_37_0 : Span 2 25582 37 3 1024 := rounds_sound (xs := [(128,512,0xa8efa8ac3afb34c206c523170ff55b1b1586cc9046b08413929c12e188717a05412981a4a1e01b2580ff0581fa598a156439cf4f81340df47214681e0c90e0303491a788120830380914246350),
    (128,1024,0x6c654215f1bc87dc4afe5e5a8a5ab25f263ca21650f220390a42c7386cc63d811ac7ae01e56cb31a01b0ff398ebb05a265fc86c1c810a9d7d004d84701440a494fd85ab211d80136c04e51341a63),
    (128,2048,0x477020e183c019b3727678a834c79c81fe9c70df846160e436b0d9cb36f02a643e99b2930973c3a87f85725e7a8c6ad00b019203f87fb83641a52ec17d1b1547f8e6c41e938e5050accb4106a2690),
    (128,2048,0x3eb80aa32e613a430a15f9986bd2539e74d639c772410a1bff1a02f402483656613402a650b1ce35860841e4b4c3b2cb863241830e510ce6d178dd4867ed7cfd58c20e90d30),
    (128,4096,0x74d6aab008d477d04c8974786efc55e1feca6011a038a10ca1038ab9b81bc3fcf6049570078c6fc138a427c01fc1279d42c030d969856a69c2c0ccfa3840eb87fc42b0e218631a1b0ff),
    (128,4096,0x3d477106ca9b1f4f02d2afe145f9200325612e6d63065e246fc4fcbb85e2524ff069c2fa0dfdaf486f81530ff8eb081833e454270750355b6018957d65a9a1f1006056ae33ffa0f3c),
    (128,4096,0x5d6b37b39742e318505b00a872f195a858185dd9256d2d686c0087994d2860786db0cf4e424801882d619474ca72e8180b91bf9e47255c5970468352492f6374c315f62ed0819031e7),
    (128,4096,0x1cc9246065b523c46dd4fa4d72b457c0a419907fc1bc7884ba7859fb6ca4947086418e293a81970865a852513ff29000901f3652d62eb0747846c3e3a707e14530)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_37_1024 : Span 2 25582 37 2051 1024 := rounds_sound (xs := [(128,8192,0x3cc41566013b68f582e15825202701fea0032d61b420af93b8e4fd20203681b2eee10b13179016782140cc5461410383b23d406ba04ec76781bbdd14fac387c5e78178c0b102e7f0),
    (128,8192,0xfdb08791cfc86286c94e5a7115f20b8367a624e01c812584919a42fa845d070218ad87f9a0f082285b5604a824fc220923d706f481cdcf79e74214f4fb499bb80bd2589a052325f09a3),
    (128,8192,0x2361ce7c03184fc871b69703ec8466a4e3ac615067d857ba524663d5a06b01c711b479266e8702d006a83e55ab6c60e7000ab43c8e52ed613067619f1c1cd2c88238c3851b40859ab789),
    (128,8192,0x1890cf005fcc360f84316219a7d9b543fc054f5cf0af24a8a5062609b414dd801c0dc1c6495853a2d5624ee8e619051792f1b4e556c1362cc816892182d420fa00336),
    (128,8192,0x134905af4a756b5dca3f765ec800424b0a555d48372a1807fca7e1ef607083c181e05c061395cc30bd690d41fe2d9ee358d1aac8ca5610cc34ea8318d81e167f8d),
    (128,8192,0x364e9047c83bc5020d02a12ffcac983600afc8b48c2a048d6190d617721c079b36010816f8585b0bfb00eb80f3423521ab539f0441ff8d2925696b584f316e82b1ec0edfb693565794),
    (128,8192,0xe4b01ad1e9c8cd3ec245061c85b47b38420b23bfa874107fee041038ac816814857c40c1e1bb891b19101421d297cb6a47180241002d0e322078183c01ed31ef0),
    (128,16384,0xc618105468d6090420e4182869a84984092c1ed81730696e21f0da71db243e0dd834de0945090703fd83493160ca3904008c510b5aba4bd2904ed0325c7dfc105f0216d99234681353476)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_37_2048 : Span 2 25582 37 4099 54 := rounds_sound (xs := [(54,16384,0x7860c73b44946d70805760fe6b33a847de99061907f86003fc5d03)]) (by decide +kernel)
private theorem h2_37 : ∀ r ∈ [37], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 37 3 2102 from (span_join r2_37_0 (span_join r2_37_1024 r2_37_2048))) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_42_0 : Span 2 25582 42 3 1024 := rounds_sound (xs := [(128,512,0x3365a107c853ca16ddd05410742b214683904d093e46320283e421133502ec08c8dc0a794a84208d0af903300aa08e46896429e094a09f92b401404843600a29c801203f225014c8120205),
    (128,1024,0x26cba82c7a12e09f081426182390650b03286434208a8290621d77e04682a059240f9099d5590b8410e0bc609288e402c571d66759c08cf63b60b1012826f26781f825c400f26fd5850),
    (128,2048,0x600862810e037f220ca02e5735b6e59582ef0509048c0f21a96811d04864c1825fab7a081731f403411fd052e418098300e46115740d9e1b1a3903c046808e2838252306ed94f94372),
    (128,4096,0x1bf920c964e00f90147687f2090514f94ee01ac25d320a8271495f7625753c860f20417663050cb22b2019a031e82ac2278633f2414957f53e3940a00b7671750de003606b4203f2),
    (128,4096,0x29d032902ee095354c45054203901ee05220191807200aa031721042800624e0020669f24d720e0550908bd0254287e062752d5032900a5029762e106b3245280f20771044d8),
    (128,4096,0x10766e1809288489d3d00a757a75167538dcd02033f6116bb736834547901e5021200082521841f206b50a206e904a100890438589467a05af862aeca2328a60b4866db9a4f5),
    (128,4096,0x6a42cde0c682d8f23b604a7215f650187d327a75a5b671c56db229d050a027026950132b179865d001d08db5d9500a82dfe0b3a096207e9021206920cfb61d4279e0036068f90f28),
    (128,8192,0x197b023908388194d503d6d146134839bd5056c0b721bf001f47f948620e38479011811b440817305f62f2e0511578f20fb207792311414eabab611b599741846a4282)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_42_1024 : Span 2 25582 42 2051 949 := rounds_sound (xs := [(128,8192,0x4288467082cea23052668ff6e834e8d83464753545480b10884c08de0491c9604089ecb60957a28e00822e49b324ed044641b4c0bdbe0482b2a82116b00b68dbab3f088ac06c02),
    (128,8192,0x16c50ab7aa5c427d8b601b904801f710c0a1e054a5a84d422c20bb2068a30e3c86dea0f903fe83ed8007043db58a1a92140094054286222af9d4870ad05b47411a281d740fb45),
    (128,8192,0x2c5ea183519ae3a9428f92b43211c83788288a0ff206822cfdd80c72836806b955e0a0f9302b568591fa428d8455764930039c8cac0c0202da2dbadaa6c0b3a01e64db8e460c11342),
    (128,8192,0x820de203d7a845d5567c8335097015dacc340ae89836828c4034931d9069f01dfc939e466c97b144a84085e459c2c12160e0a76a0b3350ab41b914778d8150),
    (128,8192,0x680260df3d5e469a10432e7f035580ea64daa2ff36e0608831d4013642575d3f41ef0afd6c8f725a5932ad917a1a035af6346641e721766080b43fc2593842886),
    (128,8192,0x5635218c1f2c99fea7d68b1611d48390c0306014bb416d9626a4f46011955bd47a8589b5effa8e961abe420683fad9c1d472410cb265505c7d4906487c56b5956d099604812b),
    (128,8192,0x4c996abc953729475267054241c6e5d0460a5033182224056f218307cb80ba0c6ae0f8680d441470485b5710803cc978e84a7d0dd6fec0dc5031b00758283c0fdb5),
    (53,16384,0xe114a382644c8681c858146c60369802fce330147d0286541652017dd85450644403782)]) (by decide +kernel)
private theorem h2_42 : ∀ r ∈ [42], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 42 3 1973 from (span_join r2_42_0 r2_42_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_50 : ∀ m ∈ [50], Handles 2 25582 m :=
  rows_sound (rows := [(50,5,[(56,256,0xce22008f40a21b4a21cb05774700621623847005123a20700212520e11221622f0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_58_0 : Span 2 25582 58 3 1024 := rounds_sound (xs := [(128,1024,0x130955dd7b0e2242ef3dd43a884054fa7550fdc0390d907f04d934fe9ba45f903943cc53c6546172013194503be8824274d13a029d0bd22c87f12d90551fe20701a63eb814811011473c67108903140ac45280528101),
    (128,2048,0xaa8878a7a678252f462089131e748e5f3bf46031456f4a5886e42c7509c4ef589a4894ecf50418baa72f65bcbaba8f923aeb30b79b270b04e161be512410662306c89007fa404061c420a1da71382904ca10ff),
    (128,2048,0x7bd787e33e4e7b00ca40182c662f6351aca5a9a1921f8dd173c852d088906d643f82a2c59e6e3a1ff6b357d8c8d03339830418a50e05fc6a4ad465063a7c030b5ed18b43202024549fc441),
    (128,4096,0x4d3247914f06710224a0ca1a5352410d819e410af23f221cfd667dca808539a6501915da6d6f18acc9794252d60a3b224ca1e11ff87b146241f02130a59177fb12c81022463d366a412944517),
    (128,4096,0x84d45664020d92f2de2a847f3118df068a91961179b3b3da6b0cc54510fa3d787c160426d71aa810a221e212e447d29e531d1676a014e9c24fead09d251b34e0b0afa6d93c9c88f3bfb1cf39a8),
    (128,4096,0x3506f5d9f48d539f29056607c41a195f915ee5417489f83083d1200520ce092a0cf6563f91f4a719af9e268750d85310bb56b4dafcaa6c2dead15ab24fe4888793a11f2381172028320798),
    (128,8192,0x82fa816540e9244a0ae425ec04181e087f0487149fd07d339588da348922850090f2be815d505daedd8557921339dbf8a3be31e8083d289d85bc76a4fd3d443d4cc8e6b23ea60144f1b9d29784817e309493f),
    (128,8192,0x4cb04fc25e2c41a076536a0c092bd317f5a8778878975e2ac67cf25540847c5da8cc52032589b70614fa22648d693f49110f42d10f71a9cd2064a4888c672cb85205c8620054)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_58_1024 : Span 2 25582 58 2051 655 := rounds_sound (xs := [(128,8192,0x460090d14dc318fbd025c4e5f5609374453d618c6e53cf13af8abef6ace48f21fe733165f96f792099251ce27597a176681f9d1a842d170a4113b726cc639a0a94127af8b04eb535),
    (128,8192,0x6544e58a91a3a6dea3bf487ca7c4a1c94ad366710f8f90ff32dad5ac6751d56ab5253bd335b928c041144a4b48e78a892a4628444bf45632fca60dea64e2664178b1d9cf4c9a73dbcf56a3a),
    (128,8192,0x6ec9ec84e178610ee6ace9a2a8ac24bb6a69a26f2b0b8603053ee5c717e8bd3043ff338239a3198a3a32953c73f71c8ad202a60898b0c4c820b6c8a5319e505f49d543c38eba0665a8be0a),
    (128,8192,0x66927f090d5636ed4324be628fa52b3e6250f5551ff18aee42bfd1442e8bf9dae9c971c89bf375b1d2153704d3019c310f90338232b9ec9b614303952ce93d95aa4244d1ff),
    (128,16384,0x14f7d7ef5154327c6487a95a7fc447a05140cde42b571e0a434dc50d86793ea1c1741140e6045ea198bbd929f82ad9847d14ac2278d5e2024b5cd3941e3ccf81040b6baef426049b54),
    (15,16384,0x43b253c50546109ce8f1)]) (by decide +kernel)
private theorem h2_58 : ∀ r ∈ [58], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 58 3 1679 from (span_join r2_58_0 r2_58_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_61_0 : Span 2 25582 61 3 1024 := rounds_sound (xs := [(128,1024,0x2ad0091d4701224cd08041489810cfc1774a03021c017662411125b40fc14d484b0038cc50268c5f0020cab63ac07b0248cfc13dc00f014c06f428942d009c87211d408a110401b40c5849012c02a30340183),
    (128,2048,0x19d850472046be8581900e331ec268c53835702c202570ba1a49026a4f0c1c3b3690892065408d81e61696430c1bb1914300a06fc085b0c3033c6884160826a11a2cab40450925023a051c8dd80bd4),
    (128,2048,0xe437b826701142018f12b7710f7065859b4851705a86a4daada0e107f20ed14f285e523ead4bc0be964e396a16440cdb41d0600276c0df1a976134697c15f0b430168a06c08ab1070),
    (128,4096,0x2af0364395b01a7073500ba710a98a70477649e1019010b430506630779043b21be362744c5827f237d060908f12354176705af015632190051c3d211cf0549262900eb061235050),
    (128,4096,0x2bb24d306152003069f06b43cf103d8316d08bb0b2501e50afe39ef01156473c6db011126b1035b67e90917011432350b6d0526387d60f30411240903c83895009a3a0504db6),
    (128,4096,0x27f20bd4783279b6b2704d10dda30b4506b019e33a63e970738d031675039830921002361d16bcf021230f30e8d0ebb258901ee3b6106c83cfe34534c190a9233f1c8230b941),
    (128,8192,0x82384500c666c2a301c3b35ac1619304d007583cc0517a065b03271c13c0186032706caa0dd8c4ce0c67017a1a4240222454b0826801c84bf8659105a81af1054402c8431931a24c037e00241),
    (128,8192,0x34c8526c2dcb470083edda178257f27c88279c0a14b0b1632c818e5183208070784c38cc0dfe4b57010a819bd0c620e790981b1ab862e6067257b308795930288cd0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_61_1024 : Span 2 25582 61 2051 613 := rounds_sound (xs := [(128,8192,0x2210232823b8cd5611cb08178104488346ec034cfa35fc12420150b913a4a70d348672906b084f50e8060f0f004a495ac27ba03d21265a3fcc0e94e1358080823d40fb4a3570),
    (128,8192,0xc305371d78c1440267a94bf2df1c0576c37f066a84bcca0d0ad0b26e1857e40bc4781f08d7b1c65a62a07290613a59bc010e0d68148580350c16e88af0102189ec0a606f890),
    (128,8192,0x2f6c44f071e82088d29e0c1707170e0041c2604fd04191e9441c8c7c89052de162da4de400509e5809c05902559f009218984b32469d30b0b1ac2422461a4f016b81eb40b8e4f481),
    (128,8192,0x1860bc95083287bdc2a4e18ac37a7084084bbe02cd44d4b68cc3cc06b1d0967801ee096c64aa3ab2878905e6e0ca8575f19a0c171600963db19544c018600203),
    (101,16384,0x17eb65659d74d03940d0a451674121d067d4078702214a1a560fcd93b30537c174cb2be047501762c0315830cc1a1b010c8cf992)]) (by decide +kernel)
private theorem h2_61 : ∀ r ∈ [61], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 61 3 1637 from (span_join r2_61_0 r2_61_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_73_0 : Span 2 25582 73 3 1024 := rounds_sound (xs := [(128,1024,0x1611fe269d200e710d809e99c0c089bff24e9ac48400462261001984f93f21dc68623802d1018165348000c210906c04480dcc091869126002403acca3325009d330cc2e00e4c8a00e4c06606000d30e4c3600308246),
    (128,2048,0x2f104b351c84fe5d3d349b16fc8b708ed01b6c7b0055658c9820017aa8081c39c0e28c44ef807b01ef36ee6b4817a305153d80e78061990c027622880b8039863de6986c5a12ac00a4034903900091),
    (128,2048,0x10001ec068e0ea05b00b39350e6769890d417015b36b51aa10cb32c80ee41854cc900ae41c67104602a86393d80c282f5b8e263c0d47032e8ddac9d26240217c88a01b62b7821ae9c80),
    (128,4096,0x42703f48a9d01e80424cc3b233b9d6b31079951baac01188c1700fe01b0019520ee18f9a139722387311405a376c6402134c511a609c916aa097ec7aa229a016bd25e655200d221560),
    (128,4096,0x3779af2805d4db7034d823bcdd29a74cd4d00c88191021f00744d4649f99523ca8e7600b6c8980444315d021f01c6c9da02c7122134b69b6d03d734e9042e8ff93021ce217d12e06),
    (128,4096,0x9f54feafed38af3e28430803f3189718940588604245df7429197f935159b1124a053a2cea45b8067f389203d73765518002fa2b41980a284f3c4866d206db3a239edc022e2),
    (128,8192,0x270c672a6ac51fec740055c961011b0c946053d03921a3e8028e072a89eced10c0c5e069c9c4f4cd3004fe01a88c68812488e22040999dc5e23262ce022334968943331ca4189503900d640fa53),
    (128,8192,0xe94e6584a553255215465c50cd98435105260030d00ae4207021e46c94128604c5151ccd110c2160642057db20f4061002c99a63993e40a7d34579c7f5d12e204c0)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_73_1024 : Span 2 25582 73 2051 472 := rounds_sound (xs := [(128,8192,0x1da007fa008424cd0228265ae00659839d716225673c9f054c801fe6a4123eccf27f284498000c00195a650d329001854cbe80b5c0881347be5092b1d31fe2279534006a82f950eae0),
    (128,8192,0x3b680b4c53d1027a91929a12f54e9b6a01909d12e0d0605dab94ef344930de02904d4467ba262db66f4890f8057e02c33337819100f90619b059bcd07675760bb0ca8f832e271dc2),
    (128,8192,0x12a2f3c80e9b0093d712c022805f110f64c09409d20d0161eb472727fe028753307aae826ed603be039e5db7669d603438b73bb29278540e5e98a203d74187938a0057b01bf583542),
    (88,16384,0x501ccdbc0584e444a088c0176420744db87332644c1220300161118665564a06c501c6933a09082203b301f253)]) (by decide +kernel)
private theorem h2_73 : ∀ r ∈ [73], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 73 3 1496 from (span_join r2_73_0 r2_73_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_77_0 : Span 2 25582 77 3 1024 := rounds_sound (xs := [(128,1024,0x56528c397847120a0634170854617448b81548d6a3500e0320d8548345d07b21c480320d84be32d043d45c5072118041e11168305020c6010e8c7f222481920750a410e4804118047f2190c53206844a10684361),
    (128,2048,0x1c916766ae445043091f346146d18c9893661a2e553055a1962509711c05cfc4be192e4df48a29050118420285b10b7d212c296c95da1e0121642c60f5a0c3253c251948ea1103220690d05308fa1),
    (128,2048,0x8d047d1a4e1ea6467954790ea1d565aa85d2c1d63b21207860109221e0cbb7960e929e173e4748567b5143bb838b06a41d4c1cb24ff0677951727742d5c853902813e6836d2010b7a3),
    (128,4096,0x54f4535200d27b81bb8107219ba1018565d453035fc3a6e120215a3259f61163442386014be18c2372c1a2813605a463346307b2622384836a6316255ea10db4903228c306411ed2),
    (128,4096,0xda346541ba81d39219e50a41ddc52a944e925a019038e3c1a58309456bd22b43845225e17f03a112b7212e81194137d200d2b0a15ea18601072144726d32c4c37d6156c32d25),
    (128,8192,0x3c6c9674298210a5a173ca06c669a144a91b149992454a13ac092b8cbcc212b61d30845d1e7e414d21ee18ae042364432163929065106c637e10a69340857702af3200d904a0412a8ae01),
    (128,8192,0x5ffb0458e81c276c125f0c18d96f4634630050ada584bc220320eb1ab0850728e0b25b20b0f49b706e82164191d4c9334a98f268409351532864a9247e0a81486ae4b96105e1b7bc90c42b494),
    (128,8192,0x51f869b694c742ee08ee865c06848311b28f449584a64e153a089785bec29092102088084456952c33e3192f15294758d2548c069c8dc646a8169cc2c285a102bea3)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_77_1024 : Span 2 25582 77 2051 433 := rounds_sound (xs := [(128,8192,0x2f63aaf0b8ec9f2a9a7c16ab0a0b966a4393816e12eab844824559605a0bc1868ce459216d1b098d2e4c249c15534e428d14c2293438c0a4848fd6518453f5c1588ec6c20041),
    (128,8192,0x146096fb086453260655853630c92506fa4a3b47ad08440d5b8694a34530c13db2ee9bcc16aa93dacb972437e18c192ae4b65a591010e10a13842bb4908333d1a678e4fc26072),
    (128,8192,0x27e282041bbc1c98491e4757f2d50924849f243619207f90e7ca08d3b0d61d49576d0d7a42af2e08086a58e4c258921ba905894e6a4a212f1e0e7a84f7c712437830ad3861c8271f2),
    (49,16384,0x6860cc6c1114044b2310a84455654350d1742240d90e121ad21301)]) (by decide +kernel)
private theorem h2_77 : ∀ r ∈ [77], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 77 3 1457 from (span_join r2_77_0 r2_77_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_78_0 : Span 2 25582 78 3 1024 := rounds_sound (xs := [(128,1024,0x1cec2b1cc640d587c0ed02e6cd3b08e43a13dead081a201dcb9c6f31968ab41246cb590a0a1cdb4c02e32b84bc2c2044d3e33840b1b13a08c5284c2353440b3521c85052a80575194c56300c81a810b00f508d4320),
    (128,2048,0x50a0188cb680b0275c0e7d89a3242397eb434dbd90450504650240f001137da63d604bff601d8c6815a282d0426c4fa08a1234216042540d9932f52dc6174c0f02ae33e847da50176027c62d141680d86),
    (128,4096,0x72b58e5359f232d35b238b504d0580d30e1063937b0241f5087227c681981bb635f228b64ee07d056cb565c2420226c25282383572f93390602354f23d1003021bc559f20e46119b5d2039630576),
    (128,4096,0x1d71ac102d02d1d1a1635eb003d95f9ec29113a132b698053630e33a530d1049b507a308493a1002932db26ad0522c4493a04259024f4244759002305344a8936391db1beb02d06ba0),
    (128,4096,0x63dad8211f6b7567107fd0065358829a103adb0c0516b2156094203605ad751b509e451a76bedc8c6346b602d0638eb060a07556d0a8e01fd0b4c59fe3b24631230a8651f68876),
    (128,8192,0x87a10e6365591920926a01e900d192be821fc103d30e100dd388a6c94457e8828582010adbf2623b36e601746e5a04382a7fc8f9cdd8e920920614119640922b844023bbb2274074a60505),
    (128,8192,0x98b09f289ca980442a3460176151041881cc272c021604b9fca01a0d6104f3950b420dc6af4290195f532c0391821c53db7eab6721bd942508f846207250990d7c808a10945469a8bad42150a890),
    (128,8192,0x1bc53841dfad413f54c1338da75b50321cd8d48b26f227f1d2fb1dec10da03042c7f24c12101a04ab14f4f69aaf0a45b105061c1a9fb182fe484328ef0069d806406153)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_78_1024 : Span 2 25582 78 2051 423 := rounds_sound (xs := [(128,8192,0xf6321a2300c1a6b0d72e02c41107d470e42ae32322b34811be56d052d629e98d87eaa460b9a12334e31041d6081df015daeb6449b54064ccecad6a74ed016919904dac46cf50),
    (128,8192,0xa51b45e18cdd7169045d00fc08228480d32cf909a40ada011935bc3649a10da3fe04b603e055813e48c1af382d090bb027d61485275080d001ecb4ba031a049013ccdacb6549f5),
    (128,16384,0x5da095e141926ea299648c9a919960c817b1b350cf5c8b040c962a280c0ebb178200c90ff444085eb91c225e3c22a84c82a0304409c2325dc880ab567e401106294022b247b81b3904c0adb120),
    (39,8192,0x9f704f7db780a26a3e1e81cb8ced647e29ec16d0)]) (by decide +kernel)
private theorem h2_78 : ∀ r ∈ [78], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 78 3 1447 from (span_join r2_78_0 r2_78_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_93_0 : Span 2 25582 93 3 1024 := rounds_sound (xs := [(128,1024,0xda874f258d26f20bc98a510c82871b686274e84e328d95ff410ca4471a056cb849c9147414a9a1cc87675e60fd83394a61254878c962609fa73d12b2e142050cac28719c835201484c122044c106843850dd00850e04352),
    (128,2048,0x7ea59c799d90b67a1693e971c3a81491c2cec8340a7b20c4f43849c94a21074e7f08fae677dc4fc522844524e93d1657a02b20596c450553c6410d430549a691b520d42071d1491b8128a478b4ca59fd4),
    (128,4096,0x4251f4c859b64748071d36c99d85ed61894878b5ed6062953786353444842695ab1c6aca79b593dd3c1259ae0a9da34bd2be91cd9018a3f52a9208340a9b5a9b2b3a3b36c137902508260893910490f),
    (128,4096,0xebc31934010a22437e643f05954905a0841d9c1a86ed9da084904b021d0296f21429e038c82449b8e87d055a4ad7c87d3dc03d29539af8e743df459b23fe5382d07d42fb89f1834d22ff2),
    (128,4096,0x1a09a5de9ebcbcef0d829afe82c25fd0af2ce8ea809a46d64f02888caafcb7b70e02444e829e43cfd144fc87d22d560d5e9084409b509fa95a290f4a2104470314c6214d67376b6a78),
    (128,8192,0xa3f85ba94610520f4569259e287615fccede125683b305153341a935f1a427e2a5254e082869cb8265811b50ae18516707a5a0abc0396803562e413312b6e852acefd1a816f013490ac2dba1),
    (128,8192,0x27253652cd686db283c521f32b28ae93ee06368aea823e0fd808f93c09e576566984e50957e007034ba19955ac3d00ce512a153390c4514984fd2b8a677886fa163c92ab41ff46970a9004e7a47cf4),
    (128,8192,0x199a422f426993a4d0d042f794602938d953e4214329e92e135ca02f1ea16402873dac1a49706e96ea59f10df0c93b833d3291c0aa6851eb0563485bf25d1cfa650d01)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_93_1024 : Span 2 25582 93 2051 301 := rounds_sound (xs := [(128,8192,0x5990ecbb5ee826dc11100bd3611c964af4801a69396ab251427d83a71e17710e2365ada90ac50b5b480e755f385d94074fae94c652c8b84e9e8ff14b9923f5d208ba502725a572),
    (128,16384,0x4333b3a5608f59e2f0c3828fee9081584a0aa44d047f0f23a36ca428d58cb02bf3384e42452689e0a1842a992889009b6a8b2ea04ba4a97c3bbc260296f4b09d18320af2ccb98774842bda),
    (45,8192,0xdea90cc7cf8a01284ec243e8d8e811e614a0f)]) (by decide +kernel)
private theorem h2_93 : ∀ r ∈ [93], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 93 3 1325 from (span_join r2_93_0 r2_93_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_94_0 : Span 2 25582 94 3 1024 := rounds_sound (xs := [(128,1024,0x820545d0c628c5b1435c6142b2083d46104b811f913413751c350d09a203bc40a47305871140426401c578a2190ef11b4d3b10604eb104c4ad425045e4070431019c4b54079c13106043d0029013107c40a003500e4),
    (128,2048,0xf80bd3141c078409099ff21ba89b045031cc1246336056a3286404ae32052b019410d415004980c3c103e2d5c454a1a318482cd511f02c2054842b087b902b11f468f801882c8208a80ac4c808eb1),
    (128,4096,0x69d02fc15ff12ce452312f7134601194083151a4775379670e535b8185b10b8151f15ef10b8a3f712d720db1178100a082f10b41033107e457752c011b3113241ab10b812a816f423af141b54693),
    (128,4096,0x3281214281a43d935e0675c1138a388a0ef13e2048315686360175313c4100c116e422012020b62c32b16790738ab29717c11bd45cb18e8145a457a03f4271f169134de064900b24),
    (128,4096,0x6a938b011f0115727e170ac1438150856b2787f1b1a731648e812a4274a4ebf12ce47e41cb50802b77534d810ce444b16d604af1d3311101bb315f8e652423b1d5a076c17ce4),
    (128,8192,0x1500401e25a418a121ea04e182119466809a50560a0a4230e3007a056062cf415c3236a92557476631b9899b91e5c062e01a53b6a093882173127a086c90441ab0011f5389204d1c82a10),
    (128,8192,0x75e1549500a82685056e08755c6e022d01009d04c04f2044e710ac0b4b428ee2a6f17b4081a50896245a30c809aa0580e252810e069b590ae395181a989a578027e2cee339209a1420502d331),
    (128,8192,0x1aec51720ba547320b81c45349a341b451bad9268a806712f7896c0b15203e8113f881a80fda8e5f134a0bb8c58ce222630b2093d809bcea4b168e08328029031fa7)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_94_1024 : Span 2 25582 94 2051 294 := rounds_sound (xs := [(128,8192,0x94649880e94c5a2403294dd91cf9c73e03d4710c20be981d5e3c881d5e31930974e2b041010a0e8143e0320a01e38a5480f58275942438c144ced8228608cd8905c44182a354),
    (128,8192,0x5154bd682c09255826d71162500106e1624c9752a0be353dc48c61435d8f235077620cfa7ef3de592882701e0c4608e7c588627d811100a82c6222eae242738ee508f4620e24),
    (38,8192,0x7fa0ba54e28a35104bec951642a310f)]) (by decide +kernel)
private theorem h2_94 : ∀ r ∈ [94], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 94 3 1318 from (span_join r2_94_0 r2_94_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_105_0 : Span 2 25582 105 3 1024 := rounds_sound (xs := [(128,1024,0x3071140ad5101452443ac5d9167c60316688c753ac42e22d54a3132084913fa86154e442513209c1541c5ba424453915c904a22ec4a0441c45f110445c433441710108bb11254191104468201440a204204910c880a2),
    (128,2048,0x1f41401102d43291208a03117223ac43fa85f1722a80c6a42259520e373c60313e8236a2a79017153c84ca2a90a6c113913344ba4665117227644124471888915688b54469a8bb142e2dcd4898b3e2),
    (128,4096,0x1391515520f1161541518ef140620615a19111b5014264f12155611565e25aa42e3552c27d844f9506820bb115a27304410217515a846d4462820ad15e6800515cf10aa468b1241167f11d914e44),
    (128,4096,0xa6711b5138f5a0a4d8d56fb1aa5134312f82b9e29171241172d14631a7825cf17f31c37162823051ac31a40229e41222ba11b7b51bd10df528024f75415190b125d16da8a9449ce2),
    (128,8192,0x15d0a2962c9e23342098282b44abe432951ce907a228ef16771164082e484e4413023b2460004749133b898944ef62787152588eb114d3a4ab11fa8b0d4572624ab117511109002e244c2),
    (128,8192,0x3acc4d5226fb149c10eec47d844f9545b114555202331f14e74048a00644844828024f109f0a29dd18e58b1410b9e22e442c8131f0947e20dd50eb13494545761c1561a88898812886bf1),
    (128,8192,0x2811e9eb39713128a0a896d62415140d533f886948004276d24151050d4ad9151210e9c49a541faa98f893f444ca286221b6897fc6aca24bd108a894cd64b04878a19a143c450dc53c7d84a371),
    (128,8192,0x73d43e852e82108ad1509cb221b51d84134c546da247912be8cd822e9d0b6b1a26ab64c5dec413f5836124ec46b2ac37103224f2449e22adc406e4378a240e2faa4)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_105_1024 : Span 2 25582 105 2051 223 := rounds_sound (xs := [(128,8192,0xc4d525423e80bf92a4224c50155946a1637f2436a2245c633224631f62882e46e723a2c4e8a8cc30954a20ad176c241f088c624062bb61443d606c8f4082a58a3f92a5e28fea),
    (95,16384,0x5c8b98040d411640803fac31620c8201044c598a5362cd8abeb626148a0a227ef89b8846715146e2fa288e422f3588550896d14f0ec8848e8)]) (by decide +kernel)
private theorem h2_105 : ∀ r ∈ [105], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 105 3 1247 from (span_join r2_105_0 r2_105_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_106_0 : Span 2 25582 106 3 1024 := rounds_sound (xs := [(128,1024,0x2041ba29724a505b7676155a02c8271359500f17a8eb6027c44f66e044f12a05ae32650814229148968c46412dc50244618301388024146345810f4033d3a088531180a9316183d01a906dc0a186d404c430103e8181),
    (128,2048,0x89def88ffa45489a084452a7198d81252f78a08118827841ba086d471647d74a1bc193cf48c5b682ec51174cd062e500f19b4e6dc578694537b2e8dc62009ae33262a5043b185543082e05c393afe0),
    (128,4096,0x1ae51a913f31f107c504f19a063d317ab99af60ee09c812fca1f574f4a3f812f2384317ea35cb66e814fe441f134e427138232847106a410a40a8180897f021eba235049e742463b287a815c670072),
    (128,4096,0x564a041049009040e188520a4c3242b1983b19f89be13ec0e5125f46bc20a8b38fe4b30800fac3b221513f1c315471ab750dfab14153540724550162e3109886010454493194f5594a),
    (128,8192,0x290457f4701481c80d24d08e21ae345f883dc42cc07e7a285d2945cb54030711658b1604842894c15724bbed9244030d438db013c406c847586ea8186e881e258e4422298451cef292ba),
    (128,8192,0x49fc89f28cbc16d11c24d81b38196012f8945526c8228f62d989648081e2268a29e0caac49862a6c65ed186f4d448a5e94196080c50d0a654a4402a126c5e26247141b9b3a550a5826571),
    (128,8192,0x8d9120ea997617c098b2805c039810d71ca98c752682f1531d07329dc9a4f7125d20c289fab79d6e8caab1375d38c5088e2803a0f78a104cf3952f712b58d6390a40a06411df019ab1702f084a),
    (128,8192,0x527c4566bc1e068d896e4c94e297366138e34c601f214f14ba0e15608a277ce83a455fa51bc84156469f216cc5fc0330f6bbab9d5153882010122b38ce8caac0ef82)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_106_1024 : Span 2 25582 106 2051 217 := rounds_sound (xs := [(128,8192,0x111a4808a142c7dea893a30f6500bc5b8040f271d310f26f1de9c44ba43ddb4f1e546c50ff4d035df5ed5ce5794e0189199325a880e89531b670689499b72be490f1790021283ee26901),
    (89,16384,0x57c092982ba40b9caeceea1f403142b82cd0a0d18c3e4d1a98e6645691b11c8d4f1a8d48681a937e2808a3224054b99f73a045da01b4059693)]) (by decide +kernel)
private theorem h2_106 : ∀ r ∈ [106], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 106 3 1241 from (span_join r2_106_0 r2_106_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_109_0 : Span 2 25582 109 3 1024 := rounds_sound (xs := [(128,1024,0x932858f610ba0cd5053d82164e0c72920d82a537c05432bc1516578cfc91a0ce304a242d046a5890240d5a317416d05ad09c71504d9012c06c909d8cb0178c54308c033c2dc05430a840f00a8c4e912c02430fd0176),
    (128,2048,0xdb0df218543581271727ab31e35c46b7c0c01d370ab02d08438824525e7941b1199e934ad40c0d98158341acf9421308d8d59a13240bd39bb0204215c0ab815d61a86a8c937b393018a09a0c1680e03),
    (128,4096,0x5e103b108e1034761da36b165d434d095ec31310198983a384051c8344904af619292cd04ce50a520f0129740e0318302e7031e315764d166ed040a30c692b36177008e901b04be3433007832df0),
    (128,4096,0x2d641ed8543417fc1eaa5cc5a58a514c90f0cbdc9efc1b4dac4c04940b7c2130cd10e20595d58f90ca1408407fd6d18251c98086c84851c8f810c92f381244706b14349c77d010c90930),
    (128,8192,0x4f28fd5002f1a7ec22d2085e100eb195d8fea022d030982f4c0bdca088303f1a718c63064b9600c81bdd839e03b10164e17f409064537a09e1a6d41aac6d2f01ab4b919cac6c111665e92f),
    (128,8192,0x3288d99b811d496a945f58b720f7b63c81b17425924b0a524492bb05c63426833dcb035c180c6190328c838d0d86a055891d718ec40b0a44dd68d20ff7800ff06a92f34f82358c17f871a27f2363),
    (128,8192,0x207d94b8782238b2860c8c8ba0dd4548583bf4289e57bb02b981c6d80546c9b0890808de1fc6ca3f01f083885ae5e1116d98e8065243664d7762cc85130c75ec43f694e17f07b0842c146e05707),
    (128,8192,0x30daf9b4e07e311e193dd9b33919762b386d0422446d4763d085ca05e92d8c1017b901c9ca75200f08d1812f06c8e04df0193f2b51d36a0d3294c9953dc8fa2c2d50)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_109_1024 : Span 2 25582 109 2051 200 := rounds_sound (xs := [(128,8192,0x14f7066681638f43a0bae31ec83b00eb33822e1be71b4edb8ae139e3803b06e8c32ad9af005b8309f26dc635902eab288c163610d7274c48b28fb5077fa97b481374138c34710),
    (72,16384,0x85f5813b0666249c6328507f81e0a5820ff1c8c09f1005958c990497c09f161c8c03c693acd9cd9047050f9303d3252332)]) (by decide +kernel)
private theorem h2_109 : ∀ r ∈ [109], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 109 3 1224 from (span_join r2_109_0 r2_109_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_130_0 : Span 2 25582 130 3 1024 := rounds_sound (xs := [(128,1024,0x1cf93f63dc674091df07b5d0be18675cf04ccc30774d109278b41e192c87a481208b742db90f6ad120709a96876ac9f90c2d62296e2da10b45b08e6e5d93f3588be105a8d041b588212dd08220c58a2104cc751114410401cc391),
    (128,2048,0x7f1a91a34bd1b3a76e11e357c945491f02cc64ab6f50f070744d6df22888b7cc80bf88fbef21e3d0eee90caa744279a90c8af821e1809f877766908d48f9547680884491b507870442df0044d2aaa3ce8d784f613f),
    (128,4096,0xaeec74cae90d1ce86e42f1a3f022ff0cd3a288b508d49eb32aabde90e18ff31846f8755879b21391a02aa37f736d180da13f310c0913752696faa0344296125f84eed80da24e16f770204552d01e1),
    (128,4096,0x5f92df4d83ff4dd11a869a468faa1b47c644981e0ec02c96c4106284c71d9b4a8309f85f331b0ae2c96f08223b8c3cb420d7bc3a5c4ab61193fb6516d03c19a81168d611fb41ba111516061),
    (128,8192,0x1a79804106025bdbca27270929303de0060e14b31e8a3763919f0b042d71122c4949d013541ece2b3c8cad8c1a235f015226e2971199b91d90a22d746e62004cd094a796107038ae4428ac1007),
    (128,8192,0x89ee11516fcaa61c87aec0ce78808ea24c8aeb48f915dcef785fe1af8b2cd4abb42f8c71ffbc5c4418267ce78902373ffc2a0d2a9865751255c47ed126d48c741af0b3c09f9e0545f843cb7a294c7),
    (128,8192,0x4ed0d22680e7828300c6224ac7f8e2ce0480d6327ef1935e79115a2624dde996f7a4329dc1da59dd238a3315e6655ab09998eb39f46117d4b1b110f2c342004cbbad1c130a21c0c8ef6bbe854f0e7099),
    (128,8192,0x13ff70ab69b2df34a3b97093e43a7979c043d32801651cedb8951f86873c3dc36637e3c025cdc2b64fdf7c367eac2d90f0d5c5cecdca6826223f2f91e1b330cc9f8806888eeb807)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_130_1024 : Span 2 25582 130 2051 97 := rounds_sound (xs := [(97,16384,0x1f6920aaa88a110c94a1d61035b4e3e2338dc949d1ffedc4b71d5cc41376f88cfb4d10dc8b1db46bd12a10f10878fa42efa91f4cb59d68475648a484)]) (by decide +kernel)
private theorem h2_130 : ∀ r ∈ [130], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 130 3 1121 from (span_join r2_130_0 r2_130_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_142_0 : Span 2 25582 142 3 1024 := rounds_sound (xs := [(128,1024,0x1753489c76850911b21e4d4c16b80ae4345cac6ae056f90dca9c12f913716a501c13640c7a73902bd1e4c4a4508cc4106514714e9c8241290820306110101080c104507050a28168142881705ac345169c1711008071),
    (128,2048,0xc429b99db60d4a7c90365c4bbd4d24561bc0e811265286be370924f888202fc8bb0afb4c5056394a315ab7f2849c906041215719692cc4d4ea08e44228f98879ff1158d084c57aa71785a07a0542bb160),
    (128,4096,0x158879e097f76f2ad8196455bc12413523aba0117e40af26bb155c67b32de72f2594ed41ab3c686cec5c61b2035a8f98335c43c67056a90cb9e014c4f098991f52879e9bd2867063f5c91249887fb07208318f),
    (128,4096,0x80e423501f221f3b4829828aeced3055463985bcaa8e44cadf63cb8e6c5dbb9e3405b0439828d3146028259cb4c74690622a4b806282efe5d51917487ce8099e0c5abd9e93f18141331b831),
    (128,8192,0x14b01a01891518ed948f314d1d2da28a884b71041ac04dc64ece904153608059155c810016c3b42f5118a0ddb60ea0c511463e67d7fc860d727a25f01ec0639c8c626f648780b61c5e4ce7ea3),
    (128,8192,0x2f71439d051e14ecc45f15632469f8cf85067a962d4387d2b24eeb847c19e297ba7a04d90510b4f2a817840cbf4caa0a61fd525234551efe30e973a73d53e8d12efb8aa180c73e87ac0f01c),
    (128,8192,0x194f54afae7991d68caca6dc715f6ba2d051cd984930d70043186783038102055944e48734ce8782a63cc4434f2c3161609b9407c48e30172a93f9c7eb3151c708bebf82e5a4c68480890a9827281),
    (128,8192,0x13d027c141b89cfd66513c2befc6771719412308f4c407cc1b97d1fc93ba27bca01d4a3c1c4b96cb357e695b139ef9c96ca4c538935052d4f64bd59009df9dde512a81)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem r2_142_1024 : Span 2 25582 142 2051 48 := rounds_sound (xs := [(48,16384,0xa7ca7cf1a280104e9d77d37aa41e70e287910cf63b509a38d13f51a641371a0ea64)]) (by decide +kernel)
private theorem h2_142 : ∀ r ∈ [142], Handles 2 25582 r := handle_one
  (from_bound (show Span 2 25582 142 3 1072 from (span_join r2_142_0 r2_142_1024)) (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_165 : ∀ m ∈ [165], Handles 2 25582 m :=
  rows_sound (rows := [(165,0,[(128,1024,0xa79d5a56b05fc591051f4190699280c91612b16441d48699220064e72e48be130954014405e5406964414c485f445849b44c1c405514954156947a12d49074069473419044451704c14191c08120045b2020429a0e841f2),
    (128,2048,0x3bda2e925a42014afd955013b708d52242e1619569f19dde3e5f2c924d7d0fe9173a7c68fa04d30cb541f0ab9d0f0909b4bfe55f4a1128b92910e878493c3d4108c208ca210bd417b2402847d0a545),
    (128,4096,0x80f489273d7a7b741af224e137c1a8277494023261d23ee755014f672f0597c1131223e51e1241c5116102541be57a27188112546d610e2505c13614064162c13ac79681739831942f8152458181),
    (128,8192,0x47692fa84914a1992851084104a82444217c108b6c87c4a244119008405136a8a674644902d4907827214533a026d18634c2b22619191d0652499b2318a1631dc370c7123ba9058c8cc9a24e1),
    (128,8192,0x25f0447e477520612c8085f225414186dc0c5149630080109393ee7a0e433d34002a15d1c3cb086b83fd09c4054e024a0517c0bafc9298239810a8a194c8b08a05f408c3c5f84ff4284a1),
    (128,8192,0x32b1f2d8399f25ae934d35946862211c03d21c8070e38c57c10a9684b4a94501077d20016c7a8ece7c11091d4a8eb54e058390a529689647941af038b9945bb414542f208ad9e780b35d4),
    (128,8192,0xbe290df04a7e81407db10befc81f70c07abf39661d2a50bc9d432c2af7797ae5a007002966d488f286b0566e0b14c80f42b5415cf944e057b68aba78d390458735e58832c3238b6ca0af41b45),
    (99,16384,0x58ad0c7a714148fb61844491172869c9f1386dd84c8f247cc8cca56be1ceae120c343807526d03c2506e95a5617c0508414)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_166 : ∀ m ∈ [166], Handles 2 25582 m :=
  rows_sound (rows := [(166,0,[(128,2048,0x206237e11ea28201c8aae9126c2bf89adc375101c219c0b9a0e611ac2479887807910380331070894841c421adcd109c340508340ce00096108a204cc40206d10442311074889611e800a0c29a001105000e942000461024213cc0508247),
    (128,4096,0x402d151c118530874304341661328008042a514ba13d74769202ea79d12c045a912a2102441ae10fe137a12ef408842b920d345fb43b740c11106d096104371f5102b4100406112ef41c342b37034423841392),
    (128,4096,0x4a5935802de161f707518ce185c836a10d34c3da748377115c913ce12dd1064810911e1905b3179173773a211ba27a21118340a136444cf01b513111015112115f563de10c113a113fa507914cd1),
    (128,4096,0x7cc02e049161073430d269772c211b07f4039e59d12172e116c00fa1cf211c3417210961f0b4598313512384835143997e12ca1108e215dab3e1c9a14eaa2f741065171120915383),
    (128,8192,0x70d1911891f393fbb40c1eb6879f4596193c868045225155b848645b508df6119110cb45b1a2441a150b20fd0108efdf06cf68f7d1748ea651497090310f708bd167e6880f6531a26c70),
    (128,8192,0x312c28e661f1090bd033e6c3a176e8bb984abe013b43f70bf444792206d65c7b8a0d00e08f4376a688ab1060e016c024202701c6e685bf027994f3ea886a462e42934072e18cac0c2426d91),
    (128,8192,0x6088b80aa1c86d870849a0c649d8551740229bdf9a54a6873911795209dc84220f4045f0d5bdedad531e1c9fa160445d2339617e2205345ce879f117e68c9f84308039430e1a12e84aa8ea7b4),
    (96,16384,0x174886f22b5109263256c22180845e202fe889f0a7d685b410f29520f1c418b115ac0826441da1382004d072f689f634)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_186 : ∀ m ∈ [186], Handles 2 25582 m :=
  rows_sound (rows := [(186,0,[(128,1024,0x9e40e60bba15355b81760270a1500c157754a4c0e39e40ad0588ec32a2d5410a34c7d302417351ed4a4601821505a085a34f809f21e8c720234c1b215d8ad0108c5a0168ce420d40920074c7b21ac86e014403500908150),
    (128,2048,0x383b0032528cf481631ca050fc68d807a802c638a0681b7903f35c18a7881a2288105ca058428d91e606841a5812f19ec285c6d114101060576049309331ae2082208d80e2130c25aa6f6c82e13502),
    (128,4096,0x28507a026f2037501f233e320d1394231c4212201a052ed368a8045379a0174207e05c135ac26b101972222005c537105ab2737252d3725853f939600453566007e046d311689d1005ab28d095f2),
    (128,4096,0x3f5375311932d6015636cb22d391205a67556d386d32282194590e060f925762c139e1827200fb5375354e006504b609b3284904dd09423216317027cd07706cbc22b8223c24f53),
    (128,8192,0x167d8cfa61dc5860c3cbc8eec01ef55881163b02c2105824e119cc4d582096c241c9932c9eeb810e03b6c0c9c8b6844aa317101c8808ca0a0b61ef189b4cd6c0c060523186b6190c6c932),
    (128,8192,0x48818376a5cd024bae43af3decb55017c84074df8c099c230dadcb428020e88254f008d82d48a56a0243031c805fa162e038e981e0a80e4012037613824012c70863be391d408de402782),
    (128,8192,0x7b71879815ba036902059282d4dc2601d3ab011f68f7f0d3f50d7d005d0941c609b25fd00c78c88ecc7a3c8bad2d0ba064d9232f1013a244ce4ba505e504471499b09590bf880f68163c0de02),
    (41,8192,0x18c5704841481e3a02f63858118f8dfea0a220)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_197 : ∀ m ∈ [197], Handles 2 25582 m :=
  rows_sound (rows := [(197,0,[(128,2048,0x1ec2a6a55a831dc93b8391c3746099c6a280b400c29141be282b06b4e7450423ace342205d848f80ec12d020e8ca5b03102e463cc81d19aa134603a4026096122d2019c82d082f002a8081c13a02c50560260c0aa089002240b4828081d0),
    (128,4096,0xc42c470ae01814682d09b211f52455e9266504be571de10a102d232b085160070270171c34652152348104712548570701954134559f032410d9243904b49173001301801342523010f834de12a703983161033eb),
    (128,4096,0xbfb006b050a1b9c3b965600123012af2b9f25cb0a04146321f96b6b29730c701277677f02e63085826c31ef239831af003d091e52cc10274789492b2050104a154d019c337906f9488101cba6c50),
    (128,8192,0x314837460bf06d282fa5a300656238610938d12403fdeca01c430af19064037607d9618e0b7af007e4294144382410c388689320b408ff40470a21344514b09514ba02ca1081f383c083283df0),
    (128,8192,0x4831cff025f729fc821d968fb841413b92c55c08c201010ae0842906c3bd018307308548d2c826e3015a9112c036a0b861717815360996529f293b81be150407102b60b94b185e442a672),
    (128,8192,0x154c865291d414d99049960860da8114a0e13c308d366818473c3748f7240d1477a39dcc2690a71a70ce856506eee0f4f65091b3ac06c0273851ea1838ca2d2412505181c901f0cc278f4),
    (128,16384,0x4ea84cae58324a027021e0c4b10636041c90743c1db94682851410735c8802167e41f1b0362948c615b9404a504d9056732195941e234ae854d65254490c3056d48345a05ed820b8669a4aa9058b400141),
    (14,4096,0x3ed2e770)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_210 : ∀ m ∈ [210], Handles 2 25582 m :=
  rows_sound (rows := [(210,0,[(128,2048,0x75ca39889c441037e06e12d29952162a3500e9825a555609999a80071216e00200b54ac4001c450c157820a5382483c0c49033c31243488198174012441d000a9125528601c48240036213241d0058a8a225e01882c907b001c40b201f28052),
    (128,4096,0x9770327006b075886ab85c69263c2c92029525a57a384bcb236549e551b003300f520d2249e50a124e6269b0101935622ff004e912c81a1e2cc00da206924ca239590b6502a94ce6480000c041781c784cb01022),
    (128,4096,0x4052e99526a535629da56d702612831680009bcb1b950da2cbd283a56aa27c2255a20740182215b016e569569a8b8ea525e57a6248564e958c784e6282b08e55a6169995aee240a29d1223c0a580),
    (128,8192,0x1cfc4bdf26073d297000cb49f6cc0bc1fe97526f78300880fa4e2250ba5bd520c1e1236576fdc18547a4454521ab123ac0184ce06218f108f006ee0fb70148a8b3007fe003620fc5945a4712cf2d2),
    (128,8192,0x235e0e55257180d402a1e01e921bef3a15400c480405e20281c2412b2a8042eab9854cf4440529fc049654612b104c1f0a93e008da4c5cc15780c3ba8ff083159c2a9974981e3fc8fa4fec0),
    (128,8192,0x2bde2dd618680a76b4208a7be0e0d5a4b147c495ef127a21beac6f48598031d5c5d33318a4f44480015786e1c06a610970704aa54e2f144cd5678d2905e262606f92b56b2958919809080),
    (114,16384,0x9b66181638895e11e8506405920b858825246a656e3b7b254f092123ed8f5207b0128197579415f026dc095707cc49fbf804f545ca945e2054e5450e0b4263a3483fe55d6003680)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_213 : ∀ m ∈ [213], Handles 2 25582 m :=
  rows_sound (rows := [(213,0,[(128,2048,0x9414f229b1267652b0454a08cd1fa4b7947a280d27242aa9cca082b22568928450a1af45e4aae486f90147068e4b5053913d23a4244c83e28b812fe456048028cb209823bd056390a501c22ec8413828101b41f50260867200a802d00808381),
    (128,4096,0x20192009321c3730b09913493140ab2a0852a2738a1c25738cfa11e3c0da2e592f0a412295f9351a21091942a0490f2085692f629a20811a054a2f6d09e910bc085082f0aa692aa0ad7090408c42bf4fa138274eb4),
    (128,4096,0xfbc81651b404a6c9f41c459ea448141de684664d7cf40a7fa606920f0b6229649561a1840a803e6e960d11f1b81497475521cc705b43ada71980f251fa15ae102c56b52151a4585610d34341fc76be1),
    (128,8192,0x1e9e82e423521fc0b7b84a0a843128352b9704d10a95c11b72b880507e9111a6059374d11f68e3947a50972c946c28d812903a9f044728da614e5921d0528d6a4fa0b909fd8bf866796ea41d21),
    (128,8192,0x5184dc4b77877210b5251628a15e13fba2ecc8b7247901b6f0da596be8351d46a10965529d4ab9015b8a05d481764ba5415209a8049928c5875da095f84b1e461676ff931cc8ff292c14),
    (128,8192,0x4b1179dc2d27223ca170c8c0f1d77a2bdd2a414dd294352dfd923cd263c3bfd4866f11c9cf2ca6d0167594a3aee7c30a811a693de522b9712927403a4994b5c39b27762a2ffada84236a1),
    (107,8192,0x34968e75a7790ede85eb692e8b299099605c24fb5817af908605a3820345cbca0b9c93b8ae81aa5b90d25311028de7e819296854b5715d2bc6a028522dce31c1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_217 : ∀ m ∈ [217], Handles 2 25582 m :=
  rows_sound (rows := [(217,0,[(128,2048,0x4f3344dbf34aa61b08c308438ac112058b2cc799aaf36422abcc4cab6f1510442ccb3602710e4c0618c94210c28885e180b989c44144061891880531150314cab12f198821086b984e21e6627c41688ad30426109843986c20aea034c1598393),
    (128,4096,0x20a2369314ac9182513546f31bf3642252330aea3ba403311da63813071319b181c60ad301066fb37899749904b31d266ae66573087100f35f736a222b86315159711e662d04386c2c4253d1143354932d642888),
    (128,4096,0x8429a2682e426424c1350cc34c676e8c484b108192ca04602139e11ab680662a0f3468228d3c0022f33ae0405116ef941ddb4c28eb312025e3381c614445366aaf355e676f3b07393f563d327b3),
    (128,8192,0x65732b221098c8d8640630d4b221a26c020e29c620a67e60fd3838db5f4c38a6a9b314e886fcd57330ad515798e11858eae2936829ae24e11f29d46339206b980a22b4535839c04e46d26ba73),
    (128,8192,0x863393f34f5e5a8e26a738c5888d4eb32b4b2c1d740d5cc14450444b778a870978e147f881d49a27149308e88b74e2066b93364223f18968327e31a36607d183218c308369300e4c62a20426),
    (128,8192,0x768ce21a399d38c413bf4d7e264b06c8ccf080a2af352f313211bdcd5063539555ccae24c36773564b89333c0b7be69a2640b21b844a6cc523353d13081af5e665a68ac20f9186ae6a4d3),
    (99,8192,0x6559a614d56626573d6b44a267bf2717b352b9850cc5dc98853e9e89524fe3a700731a2332b98442689b300b9cb11837e64339708c8e61aa0723313)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_238 : ∀ m ∈ [238], Handles 2 25582 m :=
  rows_sound (rows := [(238,0,[(128,2048,0x7004a72315423e2079c95385312c6416c600724c112e21c05c58a9e43f28ae4057aa9145402bc80bac25322aaea6d454804f514623580c0a0a811ca828c44a103011f480f9033905501c8220042988a9001c801c430d8524098205c412803a7),
    (128,4096,0x1950dca80362884134e2dd48184e55a80a6248847fc43c8ed83e90dcf4f4d40c49f9ab21ec82b703aebaa3931b8af32191026788100a212360a1eeb95b01fb205690f2ad4557163c11d4144943371297d417130144e01),
    (128,4096,0x256915b82969f41823e04ddb13541da47f9ccba6f5abbadc60c97209999f25324d200d02d33947b54d505e3d0f7114e47e016ac18171c501bad49a71349b3654120d18dbb8c11f64364168411e4e1b4d),
    (128,8192,0xde816ac4a5624cf1398144d49f9380565e33fd21e71e06e799f67b9084cb7b2af4ff2e417149ea2070622210064096e18340bf02415022432f250560c70b107320a2404cc901853e522d89cd4c886c1),
    (128,8192,0x236026ac1a058da8919a63a1d464e8113c454a901b1a100b7204612962c109fae07c81be28d7109d22f5912a443deb0440a469809169c0c1b4d173bc6bf59c6b4f13c1030c5704048840a67),
    (128,8192,0x63d21f5eb1e62a16b5cb30aa43d6238814c67bcfab01be415f63d387e9f51a9ddd460f8c70c7a26293bdae0845bc61e4e63419cf88dcca140342017c40b5792a7a90d501287183407c498d27),
    (60,16384,0x566b08b41028da24570fdd40a363bdc4c1f101c051db117d50649426f0404d40d6055f0123c512310)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_253 : ∀ m ∈ [253], Handles 2 25582 m :=
  rows_sound (rows := [(253,0,[(128,2048,0x931e47e46823f497289a2be30a2d1ea42e9015485eca28d110a0fc3c4694f08bb02dc65a4bc7fb03633e4e1cbdb29c303da690c7fb09c938a462601523f0a857ccdb0d9c1446331409381223e368c9068e02be150466b0203156c07a42e903a302a809241198f),
    (128,4096,0x39f24e955f1f4e072511c6af2ce7465a653d730af8051ba6a4f5c325f34785f2cf9069a52c5382603fdf20cbe0d2c0438f0d0952848656144d0578c98d9a44c7a76399098f0d035a032d237e090a5a43fcab8afaaf0a180ff0ea922252763),
    (128,4096,0x9303bc434f852cd2d1f65e43bca747d62a94b8e3d8e90d2153a1fe34e4bd36596f5888873848ed0d14f15024f916af08fa4f3c6e283049e20ff4c236ba597535e5f0732457de26ae60e60c979ca92f994399e31774),
    (128,8192,0x5b093c08c2f4e6581ff10d831fa38ae9a3ec74235b090cfd8c9d3060367a48f625b378189821ac37d49cb922a892d019950ca68e2a030c4c3444d793b263d12456379415f3e129c0d9c443fd17062f83),
    (128,8192,0x4ba8d4046a11cb94191b0e1cc26636c34f1f8069fd26fd62deb1224c7e638e7f0745163081b0e509d2511367b7b4968c15067cc6ac02bc26cb560497dcde2b346f12d5f8e142582f4e33d689b92f),
    (128,8192,0x15d8edc86f3c9a840ffebfa201a6c402465840c92ff020ff67f0ffc0b92f24d199be9135bc1731ef421a6f931d50b64e3116a473e5f4b2a060b56da594fc6f4ec19ed6d2f7586e34a08c97aac8dc202ad23),
    (35,16384,0x2bec68ac15f4bb4827c97f50d3447494527c154669de0f73897692f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_281 : ∀ m ∈ [281], Handles 2 25582 m :=
  rows_sound (rows := [(281,0,[(128,2048,0x680ab08d5c020445000cc2305117a219c4e231cd12a80a08895011510844524473b95e006a20e8119326c03c048d8850024200304798803995400e002f44cc114001b0408981f00031244020cc12881c0050803443b005420784190005002b3),
    (128,4096,0x30021c516d222d22525149f32ca2477147200e5783c07937646208c04d1133205f75125145027ee0296033c44991622073e43442460079600b912a8027350aa024400c1159a2664260715a80122024a206202791),
    (128,4096,0x92c06340e060012424316984ce533cb96dd11a602ac23a825791c1336a40c9112d684420b086ea022cd14f823ef12a804e208c9343b15173af0034f1a1f31ce22240c13100a0112268e075b146c0),
    (128,8192,0x8f3041ccd0f409440a1a23d3444c2e9af18671061c5838073f18bf008c009e800fc20108816cc36c8ca931dc04d410b22a1922348986b81a262e620527887ac4d2410a713bc22f081af661360),
    (128,8192,0x34c0b2140bfc27cc06e780c5e223318ea1316007e40a30094c021311cbe6b1644018d358ace6604401d588d480cac0cf7349c056a890e85535379d039d469b407b82b9b885cccbf880b33),
    (122,16384,0x851cd4a424c5c4a1a2229001351368c53580579c466d317d459d53236917b91012901e207be45828222d0017f14c88057f1108dc56c072d4ce8223e9dd7ab320b88b1a001590d75305489d524)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_298 : ∀ m ∈ [298], Handles 2 25582 m :=
  rows_sound (rows := [(298,0,[(128,2048,0x322488401790b1d45103f9a6190658bd277748165d192103a5e403c5c8de8df11e3040e87fd21145aec48c55212771381a77a0f7202a43d62124ceaa03a30e6a0280c5d033119461550120900d0de22687f86d0056429c40f881900ce2075c1913f),
    (128,4096,0x143290a02a5a891e21548724925824d640a88bc64487b440d4698a939c8c23b88853cd188560b4f2264a3300861d0d2bb6b386e50caa1ac0955182710f22712da42b8149ce0d326dc10bba1a5b31310cdc253966182cc1),
    (128,8192,0x77818e5d31d9c3fc836465538b49092f8219f92852164a0ee14ca6839b192dd4bca8e681527d09ae59b23fd946a3f1014110f5b52169288c04410a6e4a00f918b0a287a260121c4d3e142771106b842403cae8294),
    (128,8192,0x106060cf4ac3215684cd51649a14ecafb8b04f40b6c9acd3826895acad2f249301bc90f1497a6f132a3d02dd34ed2821143ff89f55214468bba2638870345ff40b575d66869487900ea29a80114),
    (128,8192,0x9f144c121108222821457e638dc8c66df43d9cb6c6ace4879f551de50a9127f490ac7493fb2ea64d06390d04ec3dd10f3a11db0513e2001f1ba0e21a3a2dc723d711d89a20afa824a782ec43ec936fa),
    (100,8192,0x181c15a389ec9106a43fcb490c67cc3d6f9936963ad464299af0b7b4f33476a92671ed505e18c7d157fe307ca55c34c9ea4457c66a1f6c57dea718d)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_301 : ∀ m ∈ [301], Handles 2 25582 m :=
  rows_sound (rows := [(301,0,[(128,2048,0x504560acdd0e4ab33619086d88cbc0ff23463261b518309138670715fb01893686da8c28b01dc16e8c3148f19fe53b4256581f185d620ac868c91b10831752120c6308de118682dc81d18641fe16ac55907bc13820a7016903b60d82060419a01b2),
    (128,4096,0xcc68fab3bc1cf54b904ccf90990b0f1ced1a8818cc19454b441c8018e9b441186a19c6e42c18184b9f1879a3e44936a3f191710a16b0ba596ca05cb07c914c18884b7b4a11c0c02a78480a1a5c92f13c34da14703),
    (128,8192,0x3ca1c8587f82ad8aa6c2c232e808c914eb8707a27e400329548598d0ce63c69c6688914ba2bbc876ac8af653f1b1f597882c6096cc29d7d8b34629c925219efd83d242b211dd181d585eec035650e90627079924da1),
    (128,8192,0x9c647d24951cfdf0d6ac1ec1fe6f836b2a28359b61b2781598488c8c66c2e5e904e197e0c21061be32d9b1fa0c438a4c89673a1ee585b24a3b21bf11f228181a0c5b24e79a35ec1322527e87ec1),
    (128,8192,0x1b4b25f1349046e2208e7547401203c29e604be873f29a7ba101a4f846d472058c164590b6c8be1806484f59a81290365ca2b6d4c79a80de72c7bf65b5b522d809c6510338a2b6a8c840614a3),
    (96,16384,0x16868522483ae84ed93443868a0926923e290cb5a9240a52c6dbd186dc3fe0b85374589db22ee15ddf614a15ee032f9256c49690d87e3c28bc821c5)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_310 : ∀ m ∈ [310], Handles 2 25582 m :=
  rows_sound (rows := [(310,0,[(128,2048,0xc4c15c3db613860be0ce10c35143a4cdc11f0ba9a2660a5d051a032126c45a65a9a2644268ea88582226e1500e5810fe00a65428624442ab1ea234220c480c892e10de81c000108fa10dee1b4819a03480cd416dc05a036104a2100c16882a1),
    (128,4096,0x1a7108b1d5e85d6a5c31ea384f284901160d03785bd1d40859c447cdd2dcc4e087b0f810a01bb11f36d15ca11a7480b36bb466c71bc71db729b45bf7288452d128511d610f371b51133458004e11205148731a1a3a91),
    (128,8192,0x23708048469da41addac60e4215bd4a8f1c5dc25ca16f519f27b1108558968fe61526886d102988e91107da29044458e26262d422f9442a2251a272983160c50c4748321800a5d029da886a3831218d08c684211),
    (128,8192,0x12ee308772bb88bce264c25f3b848da586a9420b37207986ec9fd9e005a6ed152092d1a51c81a2b291133b81bd0f542676123c10f8223a0bdd490842150a4380d84b3c4bfb33b064a884523abe6a),
    (128,8192,0x1e741461ddfde8e6e0f784e9bbc7dd89e8b07432311898726c392d132613f8de1a1146f6c31203ccb099475b9864eea09e03f58519683f4420f16fa768d72107ca2634470ba5a584735b36c8),
    (85,8192,0xf6254074e241fb7087fa21ec000f5916ef0ab3d14eb26e87486d14d4b62236c11a1b0c2c4819a442f72d70837dec844afc4)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_322 : ∀ m ∈ [322], Handles 2 25582 m :=
  rows_sound (rows := [(322,0,[(128,2048,0xa342b246360245105c25b30a443430986e22d1730aa474a0065d18b110514e08a9746508f705308b9949da2325452426943e2006128e43c09088512f8e67c0ca38ee113442384abc025527a2214412384b4100e214432004b405c20dd00bb8280),
    (128,4096,0xb268a9a3446ef8cb292d59e10b88f4a35fe0208811ba1232c9643dc71100d10510278598448f111a4efb76892a881ba30c8a994aff141003f8041a212a88f22179a01402f0201790f296104b41ef722472a9105520a37),
    (128,4096,0x349d0a4850a100954cc7532b5f4dc1900551c8d85025a9a1f01c7fa9604974fb10eb0250e3fa7a2872b1c8af70e39804708d1104bbbb90f4da0b62407692c24590872ce328ee1bbe782fa91d9124c10f),
    (128,8192,0x4cc1201f1347456d08ea450668fd379172bca0a797bd0e3c26940351a0d41d1668d1f411b0b8820598f0e1164d0a80464868be075d223e91078231da287a2448841ee0388429d69acd2658f16d1),
    (128,8192,0x19c4a9824f48b3f81ce7447a882146088992a13e78387134b5a31e15b70eb811ec891aa128d0d5e556d8995f4d1c8b02845a24b4d10382248d2edc274520d40ff2d3819f46aee8d840b1b15f),
    (72,8192,0x44d0bc686edc3297404625b486b8643f0ec3918065e89a6df188036a5f8b096e56f3e8c311)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_337 : ∀ m ∈ [337], Handles 2 25582 m :=
  rows_sound (rows := [(337,0,[(128,2048,0x2f755f8d1b00a960600b1271108eeb917941a60cc402038425240bf9a1f0231563d81580ca98de024cc6f016b21b31300072803488c133123fc620030016ee078870013b30e262d809d98ea0036e03083600e20030813802e985d30a8003802312f),
    (128,4096,0x53d0516348071db617a9c2199b0545330bd052a0306051799fdc952052e533d04089d0e013d9b1300090202a990621501379a25c9200317004b20340130c989025a0241989332a632e22234006b01efc935010812f),
    (128,4096,0x47c0c240a5e077935b55a60636ecd3b7f5533820fc6024936f6839f32540d2208573036002d1ce2cf8403566073376809aa0b644d0007b6481005257d2f11e641ec076f34320b226346000330fc0),
    (128,8192,0x65f03da4e0c402b40b2f043d45986ef18468588f554cd80ef3367b02540184804773870140a4e38ccdbc614404c2821b548c44ada020980a1cca2a05e83137cc2340d53196601d281e01c70e0),
    (128,8192,0x3fa27332028b420602dac1c231fe2a3d098c92601a741390060c051547abc12d9318c15b00163a68b407bd9af681ddc144330fc00e266d3c5047349102f12200411822ccc02044c6bb6eeb9),
    (56,16384,0x2ca820c4c7a81844404819216401711081d3141dd5420109649f0669c008b55)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_345 : ∀ m ∈ [345], Handles 2 25582 m :=
  rows_sound (rows := [(345,0,[(128,2048,0x334290eed4914b14f0f2adb44464214a01d484919a2160486221191c6203d53ce2f6457d89bea076e52287ab90420ed436a81411ea423e2a5540c896750e220a5cdf5050410441b88784d1134407540cb8a0414622bdc3f8831d07aa118820b8315),
    (128,4096,0x66f8da38979427e897c104120f74573e6448ea5e6261779d1130821d8a6dd523e2559d8de47d087f31400a6d113ca889c25d82875163e41bd13522665141954bd155312f8231642cb13cd544c81c445e6268b70042),
    (128,8192,0x109680668ae545bf2235c8179bb7789c1fa1db14d48a2cc41bea98e27af14f83e23010816baf6dd5e75160dc322af38823c91f3f71020896beeb6f1665132fd523500282734a89bc47cc8c7c24fc2338d4afa2128a),
    (128,8192,0x1bbc64b6b640262b25858b28c86535668abd9088c091f64884b99aa8d29003b76ef1006453f092a0eb0916f6988a6ed62462029788115470909af3bb5396893fd469f65a2427754cf440a051097),
    (128,8192,0x14a5752044fd156c1448c537882f8247550533a8baa1ae4cca24408a432ac491e2bb86454dfc46e5187a155c5f8cc809a22ec11fd298ac894c43ecba55a267b62a110c15457456e2b45d5),
    (48,8192,0xe3f517d8ce8880d6b7de25531563203595c2a465b10388aa9512bc2)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_370 : ∀ m ∈ [370], Handles 2 25582 m :=
  rows_sound (rows := [(370,0,[(128,2048,0xd2e3fce03e0f760244c4664b3bdd7d541248f50bc21980e7ad1ca23af02f664544b7806d23ce62c45668b65118eebad16a5a2301100aa84b688cd1414283946c880871d102d841bb8de1176041842198a0b046e0c480b0825103e010201130221),
    (128,4096,0x5361c5b03591aae1796d28f3b5f03012af91502ab8309944025108ed17917ad160d67d5239d296473b83872114b094e1809144e15e331a5592117b9126e12da1451115113647103769e11f3742d129915bc05d73),
    (128,8192,0xe8bf5270b808f98e2a51500961a290961260a78364b0a2544c16810376203aeb85a0c24bd208fa3a568b1084db0740223a4953a2ece62788a2e8496e07162de44845ab311b11d322205129ce87a84b7e805a1),
    (128,8192,0x31b0816d188ccda442090d0b464c23816aae205d4d25d4242472e50e07124722a600134204b8506a4eb915c180dd88d48f42f43ffa1cf0dfbc2e800344030e8501c21af72b58254d1d322d2f7),
    (128,8192,0x2c4854123cdb0ce798281ee0436b84a763c7d54656ef3d2fce21fe86592360f069108e2e20780e804d2c39eadc026f1aaa27202c8dd91225eb70da8843d0a3a394114150c5910c4687c62),
    (24,8192,0x1cc91486391e1c8c64fcc742bae16a74e928a72236d74)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_394 : ∀ m ∈ [394], Handles 2 25582 m :=
  rows_sound (rows := [(394,0,[(128,2048,0x74054db4ea00c26cd04898aad27e25e40aa20571c48a9291612f2a620a9c3250d248a025e141589ed447c5fcae8202350c83fc4d298f24e495c4c24945005d638809f88f4103944d8cc80918112c84da00c80e5303a8130417200a30c0203c42318371),
    (128,4096,0x1de260845d2664a69f62826329489c26c1493d625e243cf0912c6121f587c4fae40f4daa054a52ade94e056915f8902a487992a4f3fb123e05ad0253149546afa63014d8132b10ac2142432e345bd2050163167025f58),
    (128,8192,0x5ca806711c59233c403c934f173e9ac08186e418244c5d36fc5ddcec9d804280e14c8eaee0b16d8b82390998314a714940ba4c5262113102f4061c4c52812d43b608ff9ca762dabe43f88559c68443cf6e48d57),
    (128,8192,0x49867da17a846400cd9e604c08c5a723ee7fa2940c1791886c0e144400873520e62b3417133957e87b03795732ada2ec4a583232724b00b14293ced6b1a54a2455d9ac82d722f7b0eaea951430c1),
    (128,16384,0x680ac06c5ae0952d01540c094863c9969a90471cf2916085010b5051d57382c44c01474e94a0153804988115c41c3416b980bb05374e96d530b390814a0dec41214034c4b8943f89019016cea00581),
    (3,16384,0x22063)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_409 : ∀ m ∈ [409], Handles 2 25582 m :=
  rows_sound (rows := [(409,0,[(128,2048,0x15c134c88ec613e6b88031993530d26054c3d8a94a5740b64c28018f186aebc4d44328c06de64b00a49b96049a6754c090027331a65e9138121e021c028881e99de02fa621100a0024404e64e0851101e01da22e305a0005307e20d4c1000099),
    (128,4096,0x1f55729139c436f381c801d3723153067f807be6c1209902b9d934602253154032668015ac73201356401353186694408c331951732011db1b535260142612000da022534d9305733ea4150230405a8612c0134c),
    (128,8192,0x3d1805dc1480015f21214d594d3ad530610a218c80022d95761078c46126bce071b985c4d1e8023a841760330855e229c6045008e0081c8b5820a09c0080afe65e73159317e80edf2354041712b700f0668520),
    (128,8192,0xd4805fccc85810ea01eb9a64cc68e74ef31ea88394e78401d46cc600c3800b402753cab13a38aa726a4d14dd040ed417a71cf310210ca025ce756803d0658ce5950058e62999c95000baa33c0),
    (119,8192,0xb006ccb07da9a6f4d7e241299d6e80538051e0e4306999b41a6a1d12d49c5099a522686069798b2001e00188c8b5041f4d05c409c2bfe0086469a633ff316398cc10f604d564)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_442 : ∀ m ∈ [442], Handles 2 25582 m :=
  rows_sound (rows := [(442,0,[(128,2048,0x4cc70211f36279e51eab84c6b6057e14a5d722004bd7480e318c6324928d10f8c6333087280f54451407183c90f20c65cc42ca13814e205c80263229322482749fa4131cb85c801d41c641e2619081d380710ce24bc435383170644fc1a083670f243c1a3034e),
    (128,4096,0x36bc702a23e1993c91b920f5e2f04372968c73ac4ea06f29ec08c1e487d8d006e53e60c20d833883251e999f11b2de01030043fd354c95a1d14d738cbb192e048f29fd9ce5061d2977887837204122bee33c996c08e599f6354),
    (128,8192,0x2bec919f1621d47b06040254644a988d1b23b95165319ebab02a7920ee931b60958ccfc9c146f82424a68d238e38e4824ea33c808845093ec17f186c5074c57f626b243f211015c4d046c793432200f4e2b04f39),
    (128,8192,0x65b04d5fb1bca0338ab24d88c9acbe6fb20ea05fa04a3148876412520cd19ec1ad78b3604ea7401f20050083a2b5e223711eb8c4d5126493c018d2a212c548a845a7365446b414a6316ba5d12bf),
    (95,8192,0x12215b824a9d27765cfbc4fde0631e63aa6bffe4381751354f5ca562396d6d5b588fa083b8da544febf8239a87e8bb74887993c944e41423a5b13f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_462 : ∀ m ∈ [462], Handles 2 25582 m :=
  rows_sound (rows := [(462,0,[(128,2048,0x740622e5a9db148ff9e843cd8ed016ab54416380cd0230963d00741b1cb1ec2c8466812142cac0ea0d1401f42eb93b84a460d540b72beb04175c943228d06e6c37a1f38201b80f4111721c045c4a7808624042c47f90a80cc01d18048075004840c0819a1f),
    (128,4096,0xf304e1d068a0d8413330a9126ca175c139730630082050a0a6f304ec1fc00ea16504be10c8d447fb228425a1f0606a6a8a10251062ac21c10755029021c7950f234a883c22186030209c621c90cc239204e90345017ac),
    (128,8192,0x23f84b88910362b7090f0cf50285792eb08dc8445f28ce829aa08140f4a0374848518cd6c21c99934162f8328484324e41254421304bd2e30bae079fb069a16eb00e093e8db03a1f6e414a045df153c928b089c2),
    (128,8192,0x66b6c6a8584d90da53f8d40a2c21f3ca6dd8448d80607db46620819377160a6514f8b3052660257c6e90c3b95ff08fe4153099dc15f9f303720834844e367124a3709f0e40e023f960ca8098e4f56c),
    (82,16384,0x248088c02035c8c382870c84f105dd71dba01b7ad272020f09797dc032e8391d8f659303b0e44804aa0f0e820523fcf26869909e12b)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_466 : ∀ m ∈ [466], Handles 2 25582 m :=
  rows_sound (rows := [(466,0,[(128,2048,0x6731bd467865d0beb4b8eec7e0b316fafa2eaa9d50c18c6be9154405a42533ed268aa10f0ba315d04610f4406164424d2dd60bc23dc9f8daa1a068d446800222459010d078915d12da216d07a18e512960028484a833402681c1c10385e10c0808842793f),
    (128,4096,0x7761b23546222af9a4a3a402198221155c7b9e0ea2132f43902ca0d0aafa17605868b34d0ed9c0710ec390f90f88914391247841229a2a51d150a15b7758302a402507905a416a3751373451474b51528739d17a91),
    (128,8192,0x93d56dd524945aa3439d14268a470c71a30c92264203f690352ec222b14a2b680aaa8f806d9524745e5063734677331e84abe688c4600d232a888c29f777475392895206d9b444f0b90c9fadc44808827321e92b4),
    (128,8192,0x118e12900582780eefac847da10fbd841ee84730e6d33642b2ff1ed2663be6607a59748dd604251d1038659925d4e11e0e02298c87888204d702aa91ba230358fecad6c423dbc95c87b77462fc21fa1),
    (80,16384,0x2bcd4d9e3c01102b2e93a682af9961c28070bc8c211888b288960aaf242f8d8115e89d730bca282e92f1e6551083446a4256e)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_478 : ∀ m ∈ [478], Handles 2 25582 m :=
  rows_sound (rows := [(478,0,[(128,2048,0x6d41a42edc2ad81011423a80c05a3199329b146550b93ccb1642e41887baf17d04895137890a71874d6e9cd8aff119ae46080f91f1712a828291aa1349288cf43c99d8a2ba061c48e505711b2017900f88bfd0ce22b5c69207b108e2154012a03a3),
    (128,4096,0x5fe252443c8987fb75202aba220d3f4338a021edb58e4284311e1fd30ebabe865a9d1831aa08e7919b8d9961af200c84838aba0b09c98b600f8d233aba0c3523f51b231bda33592318b930b998988c702d91f091011b1),
    (128,8192,0x160d94a34024283c896e42ae686352232913e4461193d81f94642f1216e31b91a3030d236e6521be8f8e2dae3282838c05d90401f1027d1f0287314136419ee15d04527470414b016f137014d4dd72025c5be9bc1),
    (128,8192,0x2915102e2d1542a32714052c9270d7e46bb5825ca280827e040d7709f1c88fe3bb98a2e4e8bce6714c52a0b68022a923a818aa3c7f60b9b3ac1881d1f3528465bdd0030b241f3d20f9d1f021b18),
    (72,8192,0x4395263c9ddd0eaa0a23c4567a7935a83ecc6c59f480b53edb1cfa8e83aedc7106e2fa052d8623dc11be90f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_514 : ∀ m ∈ [514], Handles 2 25582 m :=
  rows_sound (rows := [(514,0,[(128,2048,0x36d2525a19854936b80928ee0108425ee1bd8e9dc08315b0321a363c0a82119a5de83e84939c6b45da258854e21c002cb4ac00c3a1c0424e43cbd997800be83accf820244194424444e88fa9038833442c0ff044236484f08252128004002088321),
    (128,4096,0x1528c3401070baa3b4292f3b612d4028a153835d041ff080b72c2588f05c882b337ba12111c861034052c30dc421d174e69a51664086a1083427a642473284325185114ed124040f91892230d1007440612a1a3644),
    (128,8192,0x1cb892581ff797471315031c1ca33e110712cb7c0df4a3c110e1b8f51c26e92c9169d512acc2608fae1971a3028525a3096531d1175c23aa2526572088eb11b1a234c02cc8b1e545d88013411f299945f36e0970),
    (128,8192,0x67c20a3c315a06986fec2a3309ce1899851d231a4420c023c444b2460d1c21a26e01970ea3c3dd193fcb78236dcd6a4dfc41230b4ccda85c6f738df837f00b9e816033b308784680a4fa01fe5d70),
    (51,8192,0x3ee24ebd1b14ade74589086f4442229a5109a89dcdd62913cc3a1109ef49304a2bf4)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_517 : ∀ m ∈ [517], Handles 2 25582 m :=
  rows_sound (rows := [(517,0,[(128,2048,0x206359ed471e8f18998a0284ca734b0274c782fb597ea28834bc22e845fb245620c69a8cc19027415f83fd93b181e9516c3ed94419ea952e4480c6c08ec1fe62706f11f17c6799434914031b02198c8590485066c301459182030c021e0427181d6),
    (128,4096,0x19b2820d631828a011b130b72ab2a91bd81866b12f0c4d19351b2a0989496f909aa09b1d4c2c470bc19511a1c9c151a34692a7b340b1ab9180187218c491c090c992f36438378066371a38b5668d20e43209616e9),
    (128,8192,0x259460ea9a9ce027d1a22871a338248198c85312c81fe6ea3a5f1b888cad8666c9045b1bc2478122129412a18859c14313c37f91851587928e67233e1ac08cbbac6ea11e918d51daaecd3b81281aaf0c8a025e21),
    (128,8192,0x668192259806955d66bab58ed95f538cf445dc64d702d02ecd66361c71e9530ee0f683b929cd9efcab7c10831bb6513f832f036261b3c0f3ceccc0940f18ab142e2c6338b98d22d52a24a8341),
    (50,16384,0x1a556448853f5665e25ab212550cfd52776487990e4274c1fd4306390f5aa0c2bb474ac983e9)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_538 : ∀ m ∈ [538], Handles 2 25582 m :=
  rows_sound (rows := [(538,0,[(128,2048,0x1393a7049e90596667295c7c906200c90d6f0330c9300c1e42b835d0ab411f0ce27c19020933100a85f8d08bae5757e2b74d0abae97614674c5200870608c02ac434a184208824490eda81c12a282ee47b8833107b81b404e08341021a03900938160),
    (128,4096,0x112f43863b6e29be3628c8b757c05d6af6b209f835b4e7a03acc156ed3e8208c840496239968229ce9d74bd26339a712942b0b82e6bc133243d5e90928bfbc5017483498a97387a10c989d69cf20242764494181142b60),
    (128,8192,0x71f1221210f0a596296621e05b11c73ac39cd2ec38e0512144825039a0e89245224c04e4e30ee49298c6315142127714b50025c58982af638c93a79925a2913501ae90f780e35d411c6a400243bd3d9c5e6c83ed4),
    (128,8192,0x398b7a1023dd565d8f8c9b9fd1c60e61152b0d174d5738d1fccf8fd5cd3b63e203923368819de208813415def08dd02c04112cb83cc53c039ff98cfecf0cb2965bd3a027567ce9227dc531636032),
    (38,8192,0x24685e1d711c0a3d61f5a43ec4e36f227e19946b326969dc7af4dca)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_553 : ∀ m ∈ [553], Handles 2 25582 m :=
  rows_sound (rows := [(553,0,[(128,2048,0x619df730a33c14e9e675531767a7ce3a261eab4325898c9106b354631f6dfb225130c08359a659a9a4264d0510e1c9aa45fcc143057208025e3908f732153033263184c91f184c5518df987d329e645ec21308a81aba04882f303310790091018602f3),
    (128,4096,0x133e620a39509a8eb41638f2698a3740867cc2ac40b46bc0d9b7f18564f78330b4e2d573b32869a6946a498424d77b2b390bb89c14e8f89434cfd30159a4ce6713072e5434d1064ab1039897a673066984e18f20ac61e6),
    (128,8192,0x3c53137cce0a74c755479cf8c7fc6ee4cecd54287fa3132ce702695716db136b6c0b490b621ffa861304e2670531ad44b118e588a0b183b9b4e98bee70b918b6dcaccca7a3fc0cd81eb923c330ccc7963fc468ca573),
    (128,8192,0x937aa0aefa2cce8b3460d9608d797a99e67261b319223a18f7e85193632bc483e831f0a933e7494c1d2ea6c464d72cd534968b3e55b6c4c002987607319cf63fe1307bc0f8ce0a6190343032a78ccd53),
    (31,8192,0x36d8909853f9de701d1d3816db12b6a7cadbed38ff)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_554 : ∀ m ∈ [554], Handles 2 25582 m :=
  rows_sound (rows := [(554,0,[(128,2048,0x6ea7d0803812c4102a0c782289ba713ae2838c6d8da5355265c05fd00590a30454c44832d1051626f4d01186a326c65850a4114e01f4054081d91ff532480e044a80e3212c02304c6102e02d8a0b40a1883630f203b141da81a30084099018101a0),
    (128,4096,0x2d6017234590b50207a04314b1315958197109b5124248b548100875b4d076b112a3aa7253853260c732233a4e0120e068d4112382a720908b140b208dd308c1622338a022b228144a200f3141a44f907cd73e50),
    (128,8192,0x7c95b412d414440de48eb12094a03318b9481cf2651811518a0bc913a042b2740109d0828a673a01e04b339097c6ff101cec2a55164e2451316099b34041e45b24779043e806b2015901e4a0868031e22a49),
    (128,8192,0x95389ae4fade256410b0129a4e6bc16fc68ad899fd64d6bdf170d594cd40f4e379103238bae91f8217e8187591ce42fa840ff10f2852a4c17e3001744918da8172828cf13b412db05be48f889),
    (30,16384,0x5541e5018998cf5f142c4c3ef27738020e3)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_613 : ∀ m ∈ [613,669], Handles 2 25582 m :=
  rows_sound (rows := [(613,0,[(128,2048,0x7e709506d7434d4b370b8e062630dd38bc552d7b411e83421a9e033160980b4771a85940b8b2db082f83140e718f8366204d4109a13bc5a2006c0a482ac27e53602b808740e5266c025b0a7020864bf08180d50072404c0501812308600e40151821a),
    (128,4096,0x23540c79580cc7c6f48e44c924f7b1b7391b884ae8185864ab5dc0c39870b4e76824f3ce1865981ed8252827c398648a68534e0ea188f824484db91b482041bcb84bd82ef947e1be184729167822982341b1a81171bf),
    (128,8192,0xc0c2fba056108525dd01c7743febce0f0036ba4b33c1c82084f25e8742bf601026582afc183747eb06b5e1b88dd8a05fdc5bbb41fc262e0d7a35b38279d8842003331f29f00df92494209d2bdd06ce487d4213864cd0),
    (128,16384,0x15e4085218014083d050ac0414524c07fb1fa0c510ff6e3497851a08ceb0d960b5c834060d43b3b102394c086c649049b2e085f82a1e8ade90f5534144900570c42f00ac8c2fd220a418543458c00850069591fb0),
    (4,8192,0x3a9e10983)]),
    (669,0,[(128,2048,0x7f6119d62386472ad21d04e791cf691d3402640816fe0b7471a16a136e2a1a925a4321487a2b3d49765361594c0a1836a87c05465a1ad5a4256d0c3d0f7e19428f9ce00a3210b822e04290835415a442b415c11921e3f785e087470ec20d502e08021),
    (128,4096,0x5f35e6b95c63faad09b2ff13f6d19f8e65acab8e67afa54b7ec2ba9f47044101f44f3ede259f1ad7c1af619fe75d540b387e7842b425128b728f0126f25de145d40e3824e5313210143a3820259441146b23c12321),
    (128,8192,0x2e1acc5e87f121c7a03f9c29027ea71c8d5fe1ec782b6e27f71a102a95ff850ee8b3815b70b98d26ecabc0554090c71c40a43d412416721756c7448044e88126c3a21648781d89fc6e50a85aa7f20e33a0484e84e87b2),
    (110,8192,0x189245bc12a8c7fb5307436618210f278c9d802b51400ba3ab9d21c2eb927015b31497df4de7820c6ccd1c75a92c418f3946249cd16a3d42750a289d03ce9745)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_730 : ∀ m ∈ [730,742], Handles 2 25582 m :=
  rows_sound (rows := [(730,0,[(128,4096,0x23690220b7c358b5aa26d10f40312357457a1de4139048a01ab16763241001b12da337c10a243aa72c1720272fa41ae335921e36281f2e676266243cae506f04d6900588784f2105a83f381738ec084ba8ce081a483f883cb82e508710f0f4109a30b81048a01b10642022c01c5),
    (128,8192,0x93910f0b04bba47fb4e5d7d823bb11ad8c27c968742dd42f419f5dfd391c41948877a0de08bc5106a4fd28040b8156f18cae819481b4a33271c428a52e3e5363808f4c834243d3dc80e81165b20f92782d900b828c641178815604c827dc1),
    (128,8192,0xbeaf64cadf5c91fac2904d54139210754c9aa91001685383a06a44f61e34c0a1e3061f26aab23e942cf5013a7183a30fa9d2082494c4b184b24f5915c9452f2be52973b61182065482d0906d42a44508a62f490),
    (88,8192,0x94894fd9a698f487bcc63a2827a2c981219183182143e46780b67c4638adf94026a2b7a173443f5f6d5b237b084575e4aa63ebcae53e0)]),
    (742,0,[(128,2048,0x66a1b4e8908793c17879108fa472d087e198429e962438fd662185a450aec6427e99d131bb8875325bccb083a19622b80879034171836458689d52020e76d077084f7062a89950a418e1168e4fc9f965106e82e1caea8d77136e13c038208c27e01002a90144),
    (128,8192,0xae22f2c27e5e30021823b09f97d4b7c15f0b6429a9110cea4710bc08ddb405315f1732b034873c281721e91f7537e1fe450b8839911cf082e849868b0210f9b98044f6e09a91076399b09f9a944af457ce7e8719117193f49c211c8440aa90b4),
    (128,8192,0x133e017683d9e0c3c6d9c0044aa18411e8a039481232b2d0ac24a9d149c87c9bc5115d8e293ab497a701d80bb77d188810f434883286b0ab287755d08241c82431be147d0aa31d930ecc739e7fe11aa944d1e1c6eeed1),
    (85,16384,0x13e1562f899dbc24b89e2b70a3c203b71828584c05b2c9fbf622129a12c04fc20c44d1d05fb7401dc35839eb49ba5a42e223876267c09a5)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_757 : ∀ m ∈ [757,777], Handles 2 25582 m :=
  rows_sound (rows := [(757,0,[(128,4096,0x1945f2c4082a938d68420182d0b67c01093b118d1b0ef830319198022a26de07991d8b0ff8096181080d219e48094910b289a81c8803f0ff1ce70ae120900930063605491f3001541c0307f01e031cb00c6319f603f005140a960b7006630b4309f000b0047601e1),
    (128,8192,0xda232a14aa387f88e9e256877da08a2bd7d8d2603223673831cc97b228c062055b62f48354d88cf820c2bec7f01cf810ff09bf89890067c07f0cd4a0c05021a92f1e980f0e83360437003f5a6c24e11215d6475805a40e6a4bc22201141),
    (128,8192,0x6f082d842bfa096168491915b4a493833614ea063407aac05da051693d693b218a30256497c402fac03072730b4ef25983fcab608fb07244db504d15712502af08828c21c629707b794f07c83d807fa7bc0bd6866f0),
    (80,16384,0x4cf8357c57dfe49492061903379b44ad05800d9c22bedfb1909ac21280a6f0b398376fc210592f60a862a1fec9108069c3fc33f0)]),
    (777,0,[(128,4096,0x88a4425133b58022167147312b71767139716402097531f53dd112ea1a2a1d885ae4502243910ac201a43bbd4251044a1d641b71287540713c280162209133b521d11d0412b100a2097504f104f104481375091106a413c40c710a6403e209e2028402fd03b101f1),
    (128,8192,0x236450c8c69c61c2240f183ca9dd4559226f1542513831062c831c43381087889c8407911a98aaf8886886caa1671356c42c6285480058b5e08afc84cd135489c890d88458a23ba8945104a102124275d921287b942c512d510f),
    (128,8192,0x244475e089e310868b730aace324d11c1884ac5ea6a239b12845d36ef06aa3c43d913831227e2ef0a04a10e0c564c85aa25d2255ea13c62d4c40d614dda1e9ea893109711b711d922250823f23d1c4ce052202),
    (74,8192,0x1dc6357d50eb20ebf4584981a21ff824d8e113dd469a39f7599114f8fc275a0b8a2395e458111414443440295)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_814 : ∀ m ∈ [814,862], Handles 2 25582 m :=
  rows_sound (rows := [(814,0,[(128,2048,0x395293254ca812070ea5ec25368f641327d33a7d745206dc544990fa13621f51d58dcc1530d510693215ca6682ab4d6701ab17562f9c5498a42404e2574c78f0136a87491093849b10a06e9cbb96f0e0423c4aca0e01101a069002086a27e029c2608371),
    (128,8192,0x54500d45e3072f49401b8a4c5cdb284e4a4a0118ee85ba676c639994228d15a6e0d7735cbdcf4e20252942260bae5c4b264a201c338b9c4147437629e708a267c997e8ee24fc9a48580132720ff4106a0114a2b450db4d2a4e3701),
    (128,8192,0x1378177e47c18e57deb030b2420670b649fd8fdb0548a931a0fd3f106fa82a36b461206e9d84f4560ab100d2f9032e2e68e0f18aa642ff62baca6f251c93464940702081e8516135e25cc14718b3f4c7ad3042a823e53),
    (63,16384,0x1b4833e36098629b0a609b9a837d43f50c8a231a6a85d09b254ef5c0b8ba3fcdb272cc90b914075612ac1)]),
    (862,0,[(128,4096,0xf134c326b505441818d433a613a823146c55efa5f816c5750e37e7dc43ccf9d905c82c50c19864bf9a93811613162b72165aa8d8a4216f09673b812ba719903de42621fe573056620ed606622c7434e24aa8104822400b020c85bc37d829e81248782d88338808101913f025401b1),
    (128,8192,0x12ba8f8314be6c774ca4667c5728ae8104e0ba38879115d6f1a5f823e15d01bfd0450418e47d6e02a87a363a90334d248298526923574da54033927eacc93de504b4c97281f60023025449f8255ca902b5350f698cf0522c43cf98c1f34be1720),
    (128,8192,0x1be632b0a5a3b660711a2787539fcbe71bd8d975e7ece64f2deea1779dd4379c0d6359d3cf84d86d494c923a3119042a0894493c6d824ba4a93234250d2263db130b42194c7a185d99a023bd409ecd9c44e7405e1fe8382),
    (51,8192,0x138519c46130a684c5d708fb70487ab9c571279518d1033bdf7ac47741780c19f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_886 : ∀ m ∈ [886,898], Handles 2 25582 m :=
  rows_sound (rows := [(886,0,[(128,2048,0x158ed9460ad19c7b6079000d68ceaa8ae10a94be885916444d6cd35a1ed1128043110e8825257e0a7b5088c5b41722dcc13d0a79a510805885f304036aa22b1c2b08a91165228d015a16d1032c0f4470885b310e826842f08495002203443908191),
    (128,4096,0x7b343f223801e2005dc3e1c3b0a30fb55d0e8ea45a843debb5d7d139844d8506850c1f10dcfdd19ccfb744eca832697a697985ce132d48c68678087ac496f25c44c51a8d2739101331d888bc442dd484b83e1a86a16e1),
    (128,8192,0x1bac0f3801965f3e01d8dced872f34875bdb3cdbf24436547f112110b6c499da897811099e7b38574b0c0372468d2269517088b9ace54605e112348bd8120eac5b035843b634803e13b348bd316911c4666403),
    (45,8192,0xbc47f15644986022fbe588d08a41226ac905115424d144dca21621)]),
    (898,0,[(128,4096,0x4f72927b8a43a6b691dd93d28aaebf801bfa0d8883220e28b6488c23b85093bc01022b288928890386096f08b41821445136aa1ff315a23b2106443f701a841b4b316926c40fd12aa61a3726b016f300d11834118409c70e2112510e0409e106a200dd0204034800d1),
    (128,8192,0x529ce15684ea109e18831d766094622859954114d90a9928b3a1e2a4b844a3876542044a82786ceb344f08fa01f868d8f7563a254b51e843dce68343458b0b73118b0007f460fc09f4508843c8186229151382dc6493224ff1fe2d11),
    (128,8192,0x49ba2c8cc9b7623aaaa9be93593469c6c82ee2560c87e2a499b915f47431089586c1e7b0d901708476adb0622f0987a40491799ccc5ac36de5bc4d588851ea260b40980ff477984c858a22c226af14b8b6836c29856),
    (42,8192,0xad131d68f9e154da4a231cb23771217957fe84fc345ef7)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_901 : ∀ m ∈ [901,994], Handles 2 25582 m :=
  rows_sound (rows := [(901,0,[(128,4096,0x38d25b23719014d20c3097703a2178e3495279252e83019026410c3066b66db03c921f560730222318304f832c10549232e30a902dd02a090e720a83131005d0126126411630068313030870189217700d831261073016d013d607b00e7206830870019004e10121),
    (128,8192,0x21ba124850751a7fc8b7ecc7c305ba2071c43e10a904cf82c50c1d4649701a918384048c705703f33a74c00ba083a30ae29a5401c0611c31ba827a41c00607304f508f2c01b6037230c6482e9c7dc670b00c5811cf071204bc9),
    (128,8192,0xdb200cd084085fbd858e531dcab491b7848c4a62f0cb88608592fca6d211b08547c2aad20c30203b2accb22212a5410de13dc01b60954ba7981ad599aa0d563acb2bec0c7020ed9239a80380ca0600d325e1470),
    (41,8192,0x13e8701f07c31d770c28e09843f2b82db41ab2c9f70)]),
    (994,0,[(128,4096,0x3140060898fdc4da4850970046a22c5a3b1828d0991299d4bd7112a8aada1283875c195a0f9820d09008823b8ea89c68922222b814308a020fe00d889f6894db8cda130883420ea88098033a080004a8820884d103e10f19040af80ee209a10c440825013006040162),
    (128,8192,0x2d4842fca9e80224401f102dc27b611808b6884c922ee0479292ae84320833821e27c437b09df122590622182fa0651110a225003a210f24b6b25087ac510dc68aaf42f70974492ca2ad3449e8975dd43c23191144e83894e488a5a1),
    (128,8192,0xf21411819db40fc2f9b73068992d064a29f44ea08cfa9724241b15b2a0ff6f68bc545df84fc71001de52d4881c864508f0a19bc4130d0c96818743528ca094141687ed7ff09f184cbd244614703a21d06d4367e5),
    (21,8192,0x13ce11e50932109b08bc11)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1045 : ∀ m ∈ [1045,1054], Handles 2 25582 m :=
  rows_sound (rows := [(1045,0,[(128,4096,0x5df69fc1ff40861483fc2294e4c90e0de90d9fd9b6d0208cc6c857051a8d3c0cd3592507facdb112e106c0c039e51abee22fe16119863a461865b06939d418dcd1bbb15908d9b00f4807197e900f094d38801807b07fc06ab065b02092f06610c32048502a50383052900c101e9),
    (128,8192,0xd67c2421b73d8786d4fd416e48498e29c6f14332f48ec525b2d03690931c375087c664d67e1933a58264a5fa3259b387d16143fc8a9209c551e1ac10472642496025b103856a2c31b26a6b318c969e4399828d19d88c8d46ba43),
    (128,8192,0x32a1d780db6460e12b3290f7b01bad481c24bfaf8afe135eb434829c11a8c018295415aa91f3856bd381a3834180ce82d861cba5d4b429241c24ff76c174812d8a3469f03ca0945904687825e3678086794fd8a4383),
    (11,8192,0x27ae40823)]),
    (1054,0,[(128,4096,0x86940a604b1317b62da0532b66d3118584e75f275410528a05e355601368274a70c137600c3a01932fb246672c1429b20f413afa44541ee71c6402810be30c64348103b10cd80bc10dc221d412710aba06d7052c0f410d6015c10281079408f106410286017104640042),
    (128,8192,0x398127682b908fde28431554289580c26d2fd27ed7a21e4ea09c699f49cf2c8dad21e39d374339af4878eb191d2080014b9b095a17548e50d243e8f8c5140290f160b13f0069a9838e062254112c8208041f569f7a2f62a19f456d00285),
    (128,8192,0x29c2dec8141680d682a0262200153738ac53c9925da494cbb214d7d4806833e4241722115e8de7499e143ab8834c513628001300534e60422807fd1ee08fc2a12032fb1bf9d0e98c82a94bf93700c385db3201441),
    (9,4096,0xaa54b3f1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1081 : ∀ m ∈ [1081,1110], Handles 2 25582 m :=
  rows_sound (rows := [(1081,0,[(128,2048,0xde175d1fea0989c98e534bc4729a96607b7414803d4a09a14617a69190b2886535dc90598948b54215a729cdd412de62b0c4e18459c7a2606636c5bd992132c50ce54729872655e27d4cc7c80f122e20b4c0f2065312663a184a984d90a840fc409301e2),
    (128,8192,0x1772afb30db10fc087148417173c319d99fb4c69066a523eacd29108ab30bacbd718f484d1f36699a7565604d03226e13187b1e623fca5666c192298948198904549962fc823e4d92690f1fe80d326799cf4d28a23362de14134248ff),
    (128,8192,0xa510a20aea66abf3165106f097d554ef654eb7362e98d14ea2e75871ff1c064ba8ed9896c3295a60f9ce168b07e256f331f99e18b03cc5979d47354789e9c944c88e298475e7f1940d928821b1897ce011dd0d0666),
    (4,1024,0x3784)]),
    (1110,0,[(128,4096,0x2ccc17048bf48d50240c183c2084a8e962b897b4512bf29ee91891206f3e7138131d201a890d3281640bd11f030028523dd63db0491639f01980390b09e53db02dc03656033018221f16273303001dd91533168317f00fb0152904a203e507400cf007220456057001250062),
    (128,8192,0x17043b4aa87ecd2066a8993d3992e009106a7c37f980cbcd7ce05c123e21967ae431af04000318b4ed80818a2c245e526899c06a60adc50c030d28584872c46b4065b116b0c593255733aab321c11400cc832461a3d001d2a3603),
    (127,8192,0xe6d2bb4aa5bcd651896627ac90ee48fa214b37673df00689706566a5d505581890d4036cb2a4a2859e1a7200b810ce5929857f893da4798c2c5125d49c0e0fda247711d288862458e5247c28b8926c49f22)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1149 : ∀ m ∈ [1149,1210,1222], Handles 2 25582 m :=
  rows_sound (rows := [(1149,0,[(128,2048,0x16073fa56fd3290aa5e850ba252480e021394244ca13c3e929db124523192b017ba40b9e570b56d884a92e13da29b22ea44e85c15a5d27a8ae305b7584f216c2371d93389e154fc14d0adc1c672682784821903740042039c62087f80a421dc80f90054),
    (128,8192,0x2562c5ba438b418e17f49a3d144895280a050880ba54a498a91d25f529359c7f42889e09090f3ee0b314a06f0500104b904ac91d44fd34825c923cbc143e85b701ba14f4a1b8acf50a36780e23a5284c702cb650b6d15ed064a828c1),
    (120,8192,0x23b697f65e958e39a4c6073574b4b20a108aaaf5d825dd24f2957469624e185286394f52b92c204ec02b1417762f205219a48ce7276c4f051ac8276927b9f676c945b45c271bf93b87830a4c554)]),
    (1210,11,[(24,512,0xf466f25081eeb6943f881055e27813082104282160)]),
    (1222,0,[(128,4096,0x7f4236e53d3b440ddd31456cdce448fccb84130cbc907730da18c549e238b7a381827e1b0fdb579892230c21e30b12889190f39a61f22de030843442d88402262001c4c718e6cf06b685ba237aa116e555416441d682ac22664fc0b9836c9f826408d983cb00f90f0491079104f00073),
    (128,8192,0x23bba30c4ba210f4b793f5a9a464856acd36951dc8c5710e0da00406103c61b591c470f27e42d516e8a361d1ea402e1160d274449806b2513736b0f44248061f303d08fbd0603237f002f525907fb0e94eeaa53c433c888448a9089234),
    (109,16384,0x1627713cd2023032969e7303065872321e014034222291b8b15acc2588e2213221a24c39990f5e9444af4075dd10c41ce54d4e203d01160745f84f287343cd22aa0eea8637b401997351)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1282 : ∀ m ∈ [1282,1290], Handles 2 25582 m :=
  rows_sound (rows := [(1282,0,[(128,4096,0x64f01a213c16baa10673a63022921fa13a69157322321e8fd28fd41d083c540a6e6c0860865788452c412229a2ce0e60a223427068650609a23828bcfe98a3c7f8fb28b7088c885390f0711328700a20b8402740dc40ad1001105b713300dc4037006730b8408e102aa01070348),
    (128,8192,0x9b887efb95c46032205f4389147845bc467d66081f6686096f44b0907dc14c241b38fc0ff47d8373dc44608fe13b222b6c9f92c1dc70031aa0388b58b499962e3076d0b62993822d6c75d10b23944e327cdd3bfa1cb444942ac545e0ca6),
    (100,8192,0x7ba4545c2729df0a200185b434ece45e5592f8aec60cf8f10586203390f435a2e3d1d6b5b36dace13fc5fb99e441e247a848bc22feb51f0f40b30b493ce843da32bb4)]),
    (1290,0,[(128,4096,0x305064a391232e2c36022be30e680e7288b56e7534a011f500e358723ec2b0630ad1a0a90a1cd01c847c87d56e80da41398bf889912611f483607420f02245c22860e3618f2170519752cd030e01e9314c5200613d81d900142018201b514d00ea30b0201b50532018201420242),
    (128,8192,0x6ed61ca5fc65e484b2b0540b94089844ad33268ff06d9221c81364ef756a5587470456d1e1b1e74044c99912b75050993a28db3463ea0277935780c40436900e8e0668cd004d1db673002e8a78ad245ac0d9a369f18e48c809c3860),
    (99,8192,0x2984d495799584dd1ac54c9d84bf07ecf7e0eca2b81d7852735b6e4d1cd7176f64bc78b8a3821981024d4c8464eb206318f1a24b350a8e471463b7344824f2c3011a3)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1393 : ∀ m ∈ [1393,1465,1582], Handles 2 25582 m :=
  rows_sound (rows := [(1393,0,[(128,4096,0x4fe9b769d2018fa353872c13261bf30cc43b93138270827e6a15a60f91ff1632670c1f221444a08c4d26474c404cbeea096222f689a2410c77a66be6a62a7c8c42c63c15981690dd188a08ce4c2c4c3e442418960978f3303f9819d874980d9828883518f04e2075307840053024a),
    (128,8192,0x28d992662c2d3368644c84edb38d218f6f6981599bae6ea337699b744c0f04bc503315b38d6319e4df9e6a353548ca7fc9fbf31853a2e2b52041149544be624f13c8310d1968a638933208ff23a1072e5ca4c19e41a12281643b4cb453),
    (86,8192,0xcf198b31b1f8ce6061f2368dc6fc443d3b3246a693c6489cf6c633c069f051f5cdab725046d8b9b8247fe61e716661b025ebe820da31e56e2ff61742)]),
    (1465,0,[(128,4096,0xa6b11d66824097261f80b5a0378e02931aaa99730a570f406ed533c032a282e0357176e601a028b5008044b32f40186819531ca033a057a63ea60b4411c00b6042932d9517800f5321d30c002eac1aa01866186e06201b2004b307e003060d8209c000c0087302930060),
    (128,8192,0x13aa057abb38472be222b368b9d0c0f790a4c17413ac053a0269569e0c02a051c122801f9e3384088e42bd804440855152099b68234c900e617402d38060d40e00570c8a300c54015ec11863c1816f987e000d80076e43800c30e),
    (77,16384,0x62080a0860f18111c2837cdddc011b89955320380d1404076589806b04cdf802d598b25908acc30a05efa81e8020d10416020b8809c0)]),
    (1582,0,[(128,4096,0x710a36c8e0a1b584ab90c15149a481b3a704174f9b5d2435f156c15da21f058204023fe44224fc9a04430561915b803991b8ac29c4fa08cc343e90bf5cd7c516901b4072400b9cf4c86a1475043650855c366053908c4878e93861207d884f3866b85ad81eb81616f00710431),
    (128,8192,0x1ca0978f588c868411959163c4d5629167af10413817ae374d05e123d204294935d068bea71c62105bd502819e46652340c5d265bc8b48266772080cf041cc84581727ebfe80e9c0d5f15e8a3eec506ae42d45fe09c6c80a6224d4),
    (65,8192,0xfea0f645d4a85408dbdf3e3a9f1a6a2c7135009990810c9430188429a982d563c3f23e20aeb926d283301)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1597 : ∀ m ∈ [1597,1605,1645], Handles 2 25582 m :=
  rows_sound (rows := [(1597,0,[(128,4096,0x18dc6a9831ea0cdf831e186e100ed32ec4812872c87c3fc2541e3c987c05eda34c119594f240ec1130c96c05714d7413a259be0e640e54032695870b7c857402c403cf1044878d781020906a0dd818198f1d7005d2087610b01d5009fe0930044300a30ab0029005a305720090),
    (128,8192,0x157504830e06d2c76cf1b8388b04224354a1bf0aaa82f4c25457464338d85bf85e9a023dca8583de0d87601650217b0f860fda024c76ae18f2418f212514018832948f4e0b23052818810604602d9646380acc0dfc661501a70ff),
    (63,8192,0x2b14364c38fb85b1c0bc87abf0fab1bf24376533c81065197f43c546add0b3d595ac22f3807b0)]),
    (1605,0,[(128,4096,0x12735e8c0e01cf58f19b8afddb38a4f14e22a89ce408f4d2a8bfe43c66625f48d189fa36a4306c17a0eca2f30b9396f2efa6fa7215430da28633eb5645e4a0a047c32849d140450c70bf9da91e108312894280e28e008e090c0a0a490f413f154b06da03e506a5073403740414055203a5),
    (128,8192,0x19b4309a171fd3ebe215685cc551a13f4d30b68842c02b66b83395a3b4a90222c33ec8c11b9d1d39c100b54f248a6c6c60be69366728792cec8eb047d54db303406508a4e1c52463b2494c3d19d63b091da13f0bb74846022f827e51ba),
    (62,8192,0x2b0c2b5c532ac1ad6af425f727ba990fc87a9428cc59d62ae37848e9c212723a66284aee481d4)]),
    (1645,0,[(128,4096,0xd334c02c32a87fe63c270d978ee587fad6b290b08eb0ea581be2660ff262992d237e3290331b2819a1eb25ed2c69c023b5a6182cd8608b40e460cb8892ca70618460dc66c0a798a5a0629464cf84d43fc608c752c7bd0139481e82dc8784b084b687a181e482894f09c3051c030500a9),
    (128,8192,0xe4c38614ecff2024633920ea4cefc8df8317346c71b5e8c64c655435fa58c325974b0ce1639b05158672403057b4b42359b6c2006331f94668e1f1a84011b311f79b6c35140d8a1043894497405cd52e0143272946481538af36),
    (58,8192,0x18456acfc30607fd3187fa940e8382d4d2c7b1c64583242a5a970d1f22582ad2f0f25ed5c3beb156)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_1714 : ∀ m ∈ [1714,1726,1933], Handles 2 25582 m :=
  rows_sound (rows := [(1714,0,[(128,4096,0xcc88e8429ee8ff45bf1d4689027f4a60852648f9f419cda23ba2630d21090d293368cf0921a110030e58168a010bd291fc210b52b90875985768d7a03531a3a19fa0a55033d8d128408818c8293107098088c69066d03508e618e1807c8898006593f0d2104c0092a00f40111),
    (128,8192,0xff82d8947b843cb88808ee86c8cccd081811d169150bdf455a22aa2680a22de95ed440f2d2d88d53447588a4210dba0e01053c4bd61c47b738322012851e429df794d11f545e2c4607740599f564fb6005e144fb83344e8a23e52),
    (52,16384,0x38ca9d8c34b4c07e2a618688b03831491a2119900065111dd05eb74c1854674330451083)]),
    (1726,0,[(128,4096,0x28b90185d94c53a290cdabcd4a8487be720051c2d89ee508e084722d993778a90b92b19fa10651904a1b52111a96c5036a1dd8a0318b520ffb018997f00d10180a1fd13f00a013c11e410ef1109004f12dd41de403e7058a13f604f514e009d70f540a3106810901023101e7),
    (128,8192,0x1bd483a3638120cad4cc820914609949c51947ac3d03c9b025e418c861362a854de5c5b46e2647e18d685c49a8ab4124a543b4d1a633e72074a0fc4027e24ae3060815890b91a47e31d7883fc5d5b85c5733b42159134942014),
    (51,8192,0x255c706260b5091a0a0851a4200882adc0b9a50b8e2bc545dc81689042843c94)]),
    (1933,0,[(128,4096,0x39f0d785b864308a4d5410b0def0e0424da60750c7f9ce1c00b50c0c0b42c9a8e6105cf0ce7c0b2d82840a50598408358391c67417c407bc94ae05907f9c08095815648f619a580c4913f184f815db17d806e1882b023803f481e15f137000a302a7107001b00a2303230250),
    (128,8192,0x1d8829ed69f2e02705f583fc25c61d125e80af0c231695af0bbca3bf8c31219456424857359ba03fc0d874df036f82f1a5800f02909bab498c971a13f504cfd1c2c262461ab02ef82b9848bc3fda4c2a6ba77180c2406cd60f105d60ff),
    (34,8192,0x5552528096fc12fc600706b42c53c19324bb70)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_2086 : ∀ m ∈ [2086,2202,2290], Handles 2 25582 m :=
  rows_sound (rows := [(2086,0,[(128,4096,0x10d96a9087e68027d0baa219fa5afa61bb9a88b1b6b2489ad0b39a0ac2363a4b08c15a0d8886a38e7842e386b08ae896d29af108d0a5d116488850a170a8b804a2220887bb8068959090ea8a5800f081c2141a0158041a05b086a13f02841695060404a103a503f40100037c),
    (128,8192,0x2733ca7213548dda3265a26da11b30b7a8485c23ca195ddbba101a00a077bce8aa4c014ba16b44d4ad6385aa2297a113423c210fcf01ad15410be21299c33365854200ac020a2b0b41f4586c45276e010045ba25189bbcc2380),
    (23,16384,0x9e522fede0b61827857a12)]),
    (2202,0,[(128,4096,0xf48c7680f080e847ff2411ec127793a791f237543132c10a9865de011053c229f1b20c940ca051c8444a00e8c8fb81ce47c83e48cc9b9cd786d9169901c117fa90360f4810518af14f49d8356017931e632f9805d31dd329761cd800e00cc20d5805a01290104507d0098900820110),
    (128,8192,0xed301f2809fa09c287a394d34f1cc00a45d3d90f3e6b4208a32c1cdf01d4e8727c239610ff02117fc3430f742de2625abaa2823d1a47120890238157d6293403a2085a83f481d08416829e42b1c404664e6c564b42508046c6fb35),
    (16,8192,0x44ac93373ee35)]),
    (2290,0,[(128,4096,0xf2de59ce188af8841a1c1d7561887d84c6108cdc2e0eb60162de2f469edd085a5ce03678b51d024a6ec0db445a49b648fb94222e8b69a1b8384a0038208352ce3abd500e8892181a196c39700ff360701071f6a1c442234148c18701d610fa1040307330191033702a103e1),
    (128,8192,0x11aa1ef7a11a48fcc78978f86961c56ea5c410a8d8a1c54f13cd0353c598512240f37809232124db394b85dd0ca3892ec6bdb9868d3735e8927859fa4112279410f12516f7d150e3993f5b0ab08e7288c8616805ca1470237e458322aa9d),
    (10,8192,0x8e230273)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_2370 : ∀ m ∈ [2370,2382,2446], Handles 2 25582 m :=
  rows_sound (rows := [(2370,0,[(128,4096,0x8db995c7f8514a2cf1a7159ef1780080b17a02ad166c0550188110daad7b9a9b128c1a0d11f224c38a29080683075591b922c0377d63f520d2264701d124bc02f40024014c02ebb0a80344007730e33066500922a081ec324e601d2158c04120d5e026203f001e200b002f3),
    (128,8192,0xd324c0f8cb5806a48fd7d9680c419847f3530d441a4ec342002fd27fa912a495c63fca54ca6b06bb2b440d07e0b40333785abceaa325de94f4b15749b4807f12a48b0ef02a160a9701fa90d500bce02b12104a8c9c7fa13c0e7aa1612),
    (6,16384,0x8c0c07a40)]),
    (2382,0,[(128,4096,0x58acd650b24521e00b4543720a492f42810249a344f22e5c14d30e46377533f224905b1b251343e897b975e3771044d834896d86642001720b451e2016b23a5310132eb53c23291005050c8513a01405074225d02b101c8214d307a009c2018211f603e304d0053200f2),
    (128,8192,0x4c621604ffaf4e4fbe852835350d9128f6ae51d0983e9b258c396418c2872e303ac8c4196e0431ab924e975029354441165ca736a22b2a60358b18af3878e070f940214102004232f50396e5a7a035c230c2acac886ea7760),
    (5,8192,0x3bd045160)]),
    (2446,0,[(128,4096,0x1baa63ac8842046a7187a488270406d020ac8b0e37736fd486984bc4650a4c49029d8e8639217044780b2151f91c1807904ba054729c009289c034d1c804c907b283ec40b813950e2c81bf41034743495040d509f5cab4c3f47f83419f00d00af10cc11271010506d001a400c1),
    (128,8192,0x1e9eaadf185719b55ea14935a4bfd8f0dc6a140c168b3388e30462d04db28e80870506f2663dc73161a8db0bae015471b23489e2520a1862638d18c4c2286e239c608ab041b028cd40fb595df5fd6242670d1406dd826040581),
    (2,1,0x0)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_2557 : ∀ m ∈ [2557,2626,2710,3178], Handles 2 25582 m :=
  rows_sound (rows := [(2557,0,[(128,4096,0xe949dd3776c3d207f8738148905a4e621cd4184529cb18d285670ad68575e2a4c17b94f477c23908783129067165d3017162fde33f05b700b1c3b474cba2e3003903c3830f82f9032140d5c179037032e50194918c10d50072517c31110075c109c105000b0064303c101b0),
    (124,8192,0x5f741f88d22fd3d98a44e747d72de78d25e7dd0fa5850340384271a1fe3b50a271ba7c22eceb3a9d8194f6406121481658b1b97c30974619648784dec0f96c3e90023b1794151a12e122ac1bb2acafe4e3100008194248ee0011c)]),
    (2626,0,[(128,4096,0x85a136610f74457428e13165814080518bc4dcf41147899d2c619cd227c48e38058393a291e11d80586529d10ac717254a2208a167625947463335803451532122e12b470804041103041f001ab423220491082102040061125a0e110fd10be10cd608340c4402b004d1),
    (121,8192,0x62f95bb685944519a12f1c334245123e691d8950a8244f501b7921748e83450a691983b85984784e0608da129dd8730f158088da80dbcb285fbe6a21a3218523c0ec2223b400b113f0c8c060eb41376825847ac43580)]),
    (2710,0,[(128,4096,0x180b3450ba1bc930f1969450f7fbe9b094f15fe39e50d83a5a39b5a8899a4c50d0c5d73853aa1f83f40ca68b348bf384775b11246133701f871d84211d1c913cb753b3471129b02b041de235b3259238b4221111a12db700871061034313470c1a023707b40a34013702a1),
    (117,8192,0xd7c45ec012f9c97aab9222b953cc88d7d0604373e10afa111694a2bd85133f94f309b9601ddfef2e8b26a8cfe4a2e8e41b072db8d2553e8883227221d0b0dd42283e6311082510104c9f61684d106c04c687783)]),
    (3178,0,[(128,4096,0x49a88a299d4f1e05bfe443e8887a1de9a8bf17b0ce0cad2446a0bfe9006cbea3b4a24f8d26a206a0ebeb2f8d400cdcbb66b890ba2a08713a1683500b6ff34209da82818848a25608c50206a0c4089539b890f05570c4113312b67138109310132059414b101060554070501c20390),
    (98,16384,0x1d62e252a443aec5c0a22aea4b13f2a49d15f10245191e76b69145815d4346132223919cf164314688118e9104b146805162746d9c4f3128e50b6b15556d18542bec4af71062808cec)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_3742 : ∀ m ∈ [3742,3781,3790,3817,4282], Handles 2 25582 m :=
  rows_sound (rows := [(3742,0,[(128,8192,0x28948787c0439292731338a4954dd9c11dc10922b13048ce2d4ec60b21534a799f082d2e95411761152906692034501e9a6cc449ce6ab102d89a50863243c72261279136b88f48795289f8ea5098ae197a010091a4095c43c32e234f25e07f1060987f081062076806c9825d81a620717074480d90052e00b2),
    (80,8192,0x167184df5fb0311f15631bf4f44a755d41ea325cd619b210cca75828925c2d2f6ed025c93f10809774cfa46fcd75ec0c27c82f0305d0)]),
    (3781,0,[(128,8192,0x2a7e4585c03dc0589d2c6836f22a7b0eaf00bb85b833ed28a60c93861f252c50ff33c48dec8c66804234fe18a2c84fe485b8430191158bdec48431f9a1adc8784084990204230cdc055d86424bc35920a2b0441888d84f28042311708b2580c060661fe12f80a23831a41f2c08e9043180d5807860201),
    (79,8192,0xda637861bfd8d35047ed946549c6ec1b40d842c67e38088c36e59e4e53ccb9206d31e33031c0b09a5905ce0c81fe60c9b3d1ace8d3f867e83)]),
    (3790,0,[(128,8192,0x46a10214116c7fc96ecdf4a87322cd5c602e2e02027881ac46c84dea332609bb04e962640152100dfc93e2e5b6b1e98820e8f68224a42fd90e760e9620ba404d17f12b880d9c0c2657f129788ee0438042d750501074c414e23405038303e9c3be20d4106aa0148013a808b6066b808040b8200f2),
    (79,8192,0xeb67a233e148134633a015bf2085caab958ee09e2a12d04cfc83e81088a0724d8ece01c230fd3ff043e044a8137d8c30265f404567)]),
    (3817,0,[(128,8192,0x4e49a36a3fc7f98387740b322447fb654c533270f37d995f006990b30980c3573378212d64c026bc266919947e49a23fc1acc4173504118d91332e6ed339198090a7854e4216620e615188da9826c63c32ba046611130798878e7cc274c02e600330349047440811090104bf4156a1113035980b4403c40262),
    (78,8192,0x3d8c45e13b0d63abc7c18466625e8de67109baa540066e731d4963284d801926261218ffa96cc8347f888cc0d337313477986fd55d67218c)]),
    (4282,0,[(128,8192,0xc9f53541979895fe9e2045ae437703258878d2915be21f5709093f77301ebac5602d698130088b0954461c143f0a1a69c53c87e4520db0175c100227422edd06c601efa7e7602d96f276c077ac3fe21513124b92a1430822b641448095e85cc43c02e2213101e98552801ae061301fe81e5c02c60050),
    (66,16384,0x320803731051887c0b283d18b2de8a06a9f8247f8a09c801a694882aca492020ab20a7ff4129d0429ac4102355095d90a16c1ca11f)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_4342 : ∀ m ∈ [4342,4474,5026,5338,6610], Handles 2 25582 m :=
  rows_sound (rows := [(4342,0,[(128,8192,0xdae1740ec3609fb1fd288e61a6a4368a4d1e33011683177537cde1154a7872768bdd89635a422166f806384e2447ca5e06f1617509511c00803d327e76652c7082bdc092c056127bb883848cc23dad237805fa86e0e1ed10ded0b38857800e6a0dc8816ec41c214b301b93f02c383f440c2204821e0262),
    (65,8192,0xeb11aa4ac1f897d6846fde4fc92843c70d5b670399b9edc7fa4f10d7b425619da21c61c61ee9166a32b56385c5d52a91)]),
    (4474,0,[(128,8192,0x156711c209549ccc634b411610ff4ce0bc8c61ce44b10291224f28b7ea5ce86e419f0960ba0c8eea02c943b49881c45c047842be5997054a07ce820a836a7343d0e98c76a63a6833219f2418960e42f625e54006e124081c400c0a06b1866c453ce187202b200a9c0a5012d400ca03b9c116205229e0150),
    (62,16384,0x22d141186ad62623ac4064e3500a9cc73cd5943dd8cfc7d6298c355422260a27141bc8d21458c34ea8133c411dfd)]),
    (5026,0,[(128,8192,0x3d08bf974ce22a1821e4661a8696f2e732082d118116340850a35c173c23f1e7b90919841a00475530548128485c2b9e14bdb9e11140221b110690a50dc5c00886214089ca1cb5a209b41cc8826840ec202211478027843e22325108c20e384056018d206c202dd01288124704d081d840c220080),
    (51,8192,0x89742ab354f4807c21707b6f0851862ee927918bf6804021142f1921d493c1f0a6428491)]),
    (5338,0,[(128,8192,0xa4f59d4048e46ec8a22ea3cf4e79c2c4188253fd1b019f8d500a39065657cc2a43dfd0316178618ad4512e7421815f252d88c78a314f2ae35627e44e1fe60d44f46822ccf8748cde026a94189a954887973a08f7a652b0dd1840044820202c1f7189849f823c44f48188108c10709034b005b105918130406e403b2),
    (46,16384,0x42eb10918f056ac9a9779b9c1e13399c4fa335e0e18adff46171b4ca83c9c8b1243d7b71)]),
    (6610,0,[(128,8192,0x391087eac0d6e6f15377eb0c97a557ee88044fa037f316e868f874970bfd0c9b062a449510a0745f2e0df914c3b87ddd57ee84a91f63a00d081983ca118fc01ddc283481d116d10f3841da25b333b7b8cd2c056e1e1510bb8874872e43c1d08013803ca5f092402e0c30da0cf4083082ed002c20483),
    (28,16384,0x45b682a383d7069ef4a370e50da24c2c8cd9ff3ff792616)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_6745 : ∀ m ∈ [6745,7870,8422,9262,9781,11869,12433], Handles 2 25582 m :=
  rows_sound (rows := [(6745,0,[(128,8192,0xd6e7757307864304dbfa6d2139c614fb80b97a0f7d7518cee6492c9eeb948a879e2f8c6751a9f69811aafdb7159223d1127b2d691feaf523e12ce1ff880dcca2a3fce10404ac0b1420d1917e64ed1fe204a031a881c7f91618942245f31b36030645e662a950fdc87c903a2601c6041984688782a4c0b4800d1),
    (27,8192,0x6d8ca694f06c85c067e5cda00aff4d7a99e5f8ff)]),
    (7870,0,[(128,8192,0x48b05e92fb3c187b24d44e05a870677c411ed286b637cba4358dbf052a9423e796890f204a3f522986a08f8769d8ae2c190532bb9604f87cc0423e085c624087d901a740af24f450105cc52842b10e7d088e82f6408f2de0c011d98897082f28370105ab80e9048282413fe1631077004187f810d808740032),
    (15,8192,0xe7e32fd75c7b64feb7f47f50a)]),
    (8422,0,[(128,8192,0xe7a17f70f27138268a3d1d708a5f1c64426e835f4955768b7d469d15305c5650fc5ea851a3392a7f82327c87a8045454a8a705270a8607f96484092cc9c72d39ff16ba2688559e63d16d29d0030919f15b119c0c8f601e7408f3171449c324633114b0dd4b78df0008ca0faa03b10101012247c04a207027e0230),
    (10,8192,0xd0422fe877e2d93c4)]),
    (9262,0,[(128,8192,0x4f973b18bafcf782fc4fed027c19a71ae193fd6990b72e0dc9c54baa19dfc832bb924c9a320502fb48145f91abcc4588275d449ebc3551ae56c69471a097604c46296a41d40a2d89f8220465c00c1845cd8b29c1dd608202c9183c4c76564632de0eb21149865c41ca005a4086083c4c0b0206129e02d0),
    (4,2048,0x23f27f)]),
    (9781,0,[(128,8192,0x7236d371ec841e0461cd00e70a658e2a5a35a3c074a13d867e0d3e5589802e8d512d2c6190a9117c18a3823f0253c2da408186d74732a82cc4009ec05a113b296a400e605ad60e12974c01c861f827e2df0005196ac03a9203b60cf808c483bc621700204818583fe00150079e01ed806a00174)]),
    (11869,0,[(116,8192,0x506491d6dddc3e792c09a4a6ed947276809ca5acee40c92c5918340af8550dc5927296a7715f4f8186ada50ed2b722cc19f0a519ac27c36182a4e8d9e46b7a31e31896d838125d984771979f0b4643c2246477426918f5d87502162917d089f0c312401e305a282dd00f0202f2)]),
    (12433,0,[(114,16384,0x40a8093ab87818e9a2271b231e3073406d9ba57805bb52e8001b48ff3d9640f8005bcc81001a06480a0188e4b6c62c5808f801b44c16243d5002d200b58061249e3acd87f403ab4082882b4007484bc4a400f6087829441a7009a000a5202a000d3a83084bc1b60025001854fe0568ff0030003b1)])]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem g2_13402 : ∀ m ∈ [13402,14893,25582], Handles 2 25582 m :=
  rows_sound (rows := [(13402,0,[(109,8192,0x313ab9e0c98c4f68364232689ff39e90f1c920fb9f12493f143dc0c99d8a29450c1463d1c55dc23637b1141e86d08536a514a71a81fab0236250249e5a813f588c28c1b842d0a16aa1ab045e453c61ae4b4a1c2988be820c01001044084049f80c9003840639)]),
    (14893,0,[(104,8192,0x42bb0294861e0b6d41bc86984b42216ffcd33b015c1b9b882908fd1a59c1633498121758291c086a53ce9425c451c380acc0ff063a4325680d2c8382c2450382e15340ef0609630f48159c0382c191005f188a0c3e20093008168115002600401)]),
    (25582,0,[(79,8192,0x18ac23fd1db96ca33f5cc4489be47178948056dc68d4e258b99008f07abd42beecb638c32d4d4d0b8ec8a3d410c39123ea5b0643209f79c712854f2de01c61b080ef8c04a60857127e84404091a0472)])]) (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem hs2_0 : ∀ m ∈ bad2, Handles 2 25582 m :=
  (handle_append (handle_append (handle_append (handle_append (handle_append (handle_append h2_2 h2_5) (handle_append h2_10 h2_14)) (handle_append (handle_append h2_21 h2_22) (handle_append h2_30 h2_37))) (handle_append (handle_append (handle_append h2_42 g2_50) (handle_append h2_58 h2_61)) (handle_append (handle_append h2_73 h2_77) (handle_append h2_78 (handle_append h2_93 h2_94))))) (handle_append (handle_append (handle_append (handle_append h2_105 h2_106) (handle_append h2_109 h2_130)) (handle_append (handle_append h2_142 g2_165) (handle_append g2_166 (handle_append g2_186 g2_197)))) (handle_append (handle_append (handle_append g2_210 g2_213) (handle_append g2_217 g2_238)) (handle_append (handle_append g2_253 g2_281) (handle_append g2_298 (handle_append g2_301 g2_310)))))) (handle_append (handle_append (handle_append (handle_append (handle_append g2_322 g2_337) (handle_append g2_345 g2_370)) (handle_append (handle_append g2_394 g2_409) (handle_append g2_442 g2_462))) (handle_append (handle_append (handle_append g2_466 g2_478) (handle_append g2_514 g2_517)) (handle_append (handle_append g2_538 g2_553) (handle_append g2_554 (handle_append g2_613 g2_730))))) (handle_append (handle_append (handle_append (handle_append g2_757 g2_814) (handle_append g2_886 g2_901)) (handle_append (handle_append g2_1045 g2_1081) (handle_append g2_1149 (handle_append g2_1282 g2_1393)))) (handle_append (handle_append (handle_append g2_1597 g2_1714) (handle_append g2_2086 g2_2370)) (handle_append (handle_append g2_2557 g2_3742) (handle_append g2_4342 (handle_append g2_6745 g2_13402)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_1 : SmallSpan 2 bad2 1 1024 :=
  small_rounds_sound (xs := [(128,0x800400c10000410c00c0082040000081081080080041082040041000040081081000080080041041040000040081080000041041040040000000041040000000000),
    (128,0xc11021020c00810c30801011011000810401000000801400c20410c10400c00c10820000c00c31010810801001030810410c20400800000410c10c10c00400820c01010001000810c20800810c2041),
    (128,0xc10811400800c01811801800401020000811010c31000801831010410c21000401440c20c10000c00821401810c11800810c00801020410c30400810001011420801000c20411410c21400400c11040c0000082),
    (128,0x801011021000411c20c31430400c21011c10001c01000c10c00c20821421831411400c10801411440c00411400400001451810811801021010801000c31c00411041010c20401001420000c10c20c0141182140141182),
    (128,0x2021c00c10411420400c00002012011832002000811021401440801821c31010411001021810401800c30c20001431011c21800c11000c01041c11c11c01c00811420800c11400410c00401410001441441401020810c3),
    (128,0x1010c02400821001811040c20811800801422030410c10400000c01401422431c12052022021c01831411020802011402000411012001000402401022040001810c31801c51010c11810c01000821801c20c2184104081145080),
    (128,0x1830c21021822010c32001440c01011801822421001430810c20801812401c30411800400c10001041c20c01411c51401c21c11421c00811862070801021411831c02021401010401001c42010002002010c2144200181241180),
    (128,0x1401832802c12032c01c02491021441830c10c30c00821011812431801000811820802011851c60412000401810000c11421802410c02402411412061402401840812811422800801c01c51020412031410c3040101140100000202)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_1025 : SmallSpan 2 bad2 1025 1024 :=
  small_rounds_sound (xs := [(128,0x1c21402822820c22851c51c12811022801c00c00c30822802441012c12c01000801442010c22001820401c40002431850c11811420c01c31802422831412421400812412400802c32410411c12401c00400c3141101000100),
    (128,0x1400c21c22862411831450c12400c01c10820c32031c01821010811830801001812811800c20402800002011822000c12c02c50c03011813002012051801412001401042880802421c62490411c21422410402402471c10001c0141100),
    (128,0x1c20c01020821452832411c10812400801c02031000411830400c20002822812032801442c60c11042812010c02002801422022c91811850811411801400803021042052002c53013010403003001c20000c31c61011001411c0204),
    (128,0x1013421c10411000401c00002403403401802c42c42452820c13071442020c02811822802472012062000812441811410801401800412c23031c30403032872c10002c01420c32c11013021002c02421411c12841c01403002072403000c1),
    (128,0x1832032401433423420c01042831c53413413400812863402010802001811400413451802440402c32810001022802010c31421012001001c22c22c11412c01c31c11401c02c10c128a0c02c02411022401c2204242081342080),
    (128,0x8030b2831413001401812000402811802800003403411022022443400c33811012811003803092803452000c21412432c21400c11c30c02c12c22c010230a2890810c30802c12401010412c00401000001c12070c23431c0181241180),
    (128,0x3481012021001423831c43413053402013c31411c22000c11400c02471c12491c03813801020813800800c33c02850411010401c20001002401451820c23031c12842421811c01800c12071833020c0203207104240301343300081142182202),
    (128,0x3831c02800801c32053410412470403400003822421003861c23810c23803812403042043801810c11801c03c00c01432c13033471042c0203081186144142080302182283041141306140040300181201000200180301102104281300280)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_2049 : SmallSpan 2 bad2 2049 1024 :=
  small_rounds_sound (xs := [(128,0x3402401c11800c02c01c01431c63812c23800814033812840801423801860413032c01410401402842020004011814001c52011802002033011043003021012831002811422803010c23433843002441410c12010c01400822003c42811c1),
    (128,0x2c12072402022c03031021802013c22001041012031004023c03c12821423013c03004012812022804000c01c40821401c22013432820812000801021c03840412810401c30002801833411003403462080c22421c21823412c22c3241),
    (128,0x2022811402801c43c024508020124410204120004028200030140110140030018310044144028030c2c43421821c22420c13411453400c01801c12402431431c03830812c11832c00802494041420413822c2203040141182140000380),
    (128,0x2801c23470c01814421804013421c12414002401c03410803404403c50411422c32c10402c01441410001401821863404052c22842413c41811022402c61800c33041012c01001c52832843c32030c23812454443800c13030c0141082),
    (128,0x38438d3054411814402412021801012401001042012492002c10c21c53822c02832030c12840c02c63801413892821400812020803812813032803800402010000c31c02003c91013443023c11003c01c34470c22c4301243281144300182),
    (128,0x4800401020001c42813822802011c01012c52003011003002871833804451c334c2824043023c20c11824072c40c03c13013c02801803002420811431c13850802411c02400414021831420404434010004001441404012c11822c0400186),
    (128,0x802421c11040414481c02410402403c22c30004852c41412431403c13c94032c23c01c53432032472c12422c01810c34021011801002412461042842402012c22004004421420c13400c02c14414824402c0482387081140080481481207480),
    (128,0x4442012402001420c03420822c24014024001410813410801402833400412c00404000001021c22022824423031c41c11011c02012801003812003804401833cd2c53823014813000c11444804c10c04c044a2433801811c21800812c43c3143)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_3073 : SmallSpan 2 bad2 3073 1024 :=
  small_rounds_sound (xs := [(128,0x3c54420c13021c33810c03804834403003031810811801c22050804824823cc0411041c14810404801c01420002414802404c11413001404c02c314438b2433c11823c04041023c22c21c60c31811012421001802c03433413c0340241488),
    (128,0x2434813484802c81011811004c22c21803c12423c01042c14c12c03c20c14c00c01422002403403c128430b0813c00801c52071400413420404070003052832c13043414012c04003402c61011c11c41c01004432012810c22802001834c4382),
    (128,0x1015012025001001c03412820c22c63403082072812002800c13034021c70c01441c31822832874013020811814001800803011c23000414423031040403071c14410004401c030c2804833021413811403c42043803443014824c3405300102),
    (128,0x1831402802414c82403822043023c44064411824403810c33011013801003002034413c31800c24403061042c22420c13480c03442c11422c02412002473c02400801411853c70411400404c20002852072034c13c14c04c15023c01c24c0184),
    (128,0x1c53c01023412033404824803431c21014c34c32831001c12021c04802453424c22c02822011830c14c12004c00c02803401445021824c030308140a3c61810801803044445005411c25400403821453010003001c13813833801c0242281141),
    (128,0x3844011c14002823011c03005021404022813815423802802404011025002c44005415405401003821811c52430c21802c33813443000c13800c04840822422c21423c30815050802412c01410412400401400004c43422c33c1),
    (128,0x1402c02405803c43484421c31022463442840c33424415491011c244034110034040b1c10c21c02024824cc4c41c42450c14812014800c04872003043c12813052803c02c63413840801813401800414c22491430405441c24c10004c0403302),
    (128,0x3403032834084041424812431c12054801411c01402824021833013843004034012814004c22402800c31821015031004c12c43835844c00c24075021802035020c14000c0382500301583501202300081500080387201380200141040241000)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_4097 : SmallSpan 2 bad2 4097 1024 :=
  small_rounds_sound (xs := [(128,0x4442c21405022413c42c42c12402c010250038a4420c33435012461014415004401001843443420c21c14421c05413412023405403c14413c00c05804404832c12822001442c0182405281080280342181041180305481040480341505000104),
    (128,0x5402c61c25065813415803c13033401413c01401c04803474c418330228224230410250530114430028124018210028058938230840118140034c3811803805040c01044c12434c03023c54c70811420801c6503301041242040300000),
    (128,0x1404914c13004c02415454013442402c14002c03814c71015033804431001c22033430c254450a1c12c31c02c83c30c15012025000c04401c43412c23402012450811442003c10803c03434472c0181441180040540440143000483342582),
    (128,0x5011425435845002c65c41414401403c22431c03035425413405403c11022492423c03021441015401001822402813002c65812805801815c24820c11800c05c15c13035c05c018628708148008014234c346041302040383000141201242200),
    (128,0x4805c25804c32412c23005c12405c01012c15c02c01006001c51c24014c13814c04001c13801c00c13435042070c04432021834c14c71c43424c03c32014420803412003400414414434400401801c32810002805023c02841044422443c3543),
    (128,0x3481401c144d3c35011c05002832055021022453033410c33c21013401002822875002413c12405842043c03011813002800c01805415425401041c54830815830805412c41420415400402870004823811413801c6201140200481603581445),
    (128,0x1012c224054710044c4812c10c22c04801845825813825800c11c05872840c05053813065804c23803434003c41c44c10804c02011820413422004430401813441800003401c31432c12813062802c03c24c74412844401c23c12073c0503141),
    (128,0x1836016016003421016001001446404ca5023410c22822413402403c25001810c02810821803012803001040813c008050120348404150004050700050a2c42432021415423821402014832004045402423801021853ca3450c3401241400)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_5121 : SmallSpan 2 bad2 5121 1024 :=
  small_rounds_sound (xs := [(128,0x3832c00c11c14821c00c05535883446052844811830815884806050803063811440411823802830403c920018100018040d3422c22821c35095813413443405802804071422c03861c26034c21411451403c46431c14484c13c11c03c04c0102),
    (128,0x4c13035c20c14c00c01810822065031803022810815c00802803013004850404410003c15014405003c04091416412436401402865892013032004845cc5013822424035004823843811013802414811004802402c2301606346401300400),
    (128,0x8054220254b0411443825410405402015840001812001804023873801432854875412824013425404c34002814452802c13401c21412c01405c43c32845811c15805824c01c01025093c21830c35811015c31005803c014444124544018230c),
    (128,0x3400402800001423014c03004065c23c238414150358a5c11405c03c13084412013c02004403831c64045c05012425001016486023821006012416000c23812403806421c26004820c13c65441c10c01c0203480640401383400081183507284),
    (128,0x3ca5853c664138164064128238014264054148154060c2804801402c13415423402c05061c14442841021c03cc4c40c35401013871006464c24494433430c22834c11824c04c30c14440c06055801812402824411804404c2080341287281041),
    (128,0x4c12011022004c02c44425c35801851014c73c03831001c33475c24402c32414894c75c12405c00c118458a3810c03803841c03012c12032c03006084841830804023465440412842024010404001c4344000488201181247180200642642143),
    (128,0x2c12441c13412c03401c00c34011014801004005402896413c56401443c36413481820c16400c03430824c46811816805842401800802823c03420412060404440002813853414412804403402c53c33011413004c25c4140202582646304384),
    (128,0xc11c22401840c05465811c14401c05805c30813812033800802c03845023005c23086860405012025000005c01c44025c21812011804044012004005c14814ca4805c054438224550114248328250060b3811412c214038028044a342482643)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_6145 : SmallSpan 2 bad2 6145 1024 :=
  small_rounds_sound (xs := [(128,0x4802422833c31810812450801802406430416000402820004c96422063c11423c02816416836402803021414426414c11404c06403006824403c330c1022016c22006816c264a5826802c46c16c11006c06c05800c24853c15044423833c02c3),
    (128,0x6c16c04052846c01812c418058020744b5022004836464023835012475001c34012c34004844c65871413821402854801c22812c228038164c4031023803422c10c31c01012c01001833404024454820c25866021446444010c14810c0400600),
    (128,0x2803c01403023c43cc3412026c53013403004c420160020024344c1014413c34401004861c62c454064124264038a40a3c25830c13082411c20c02c32403834061c13c01c00816c34c15810805804c01830412c16c22c00403805821440006c1),
    (128,0x6804015804004042813822802c26c01c17025031011c01002c17013807002c00c23415023404830c12070c01820825013c434444550008118108040150b1800414000404810003c52c64803862824441426024c53c234c1c5281601141600),
    (128,0xc14406444c10c04c024118460150d2401c16001c04c32080803833c10412c23c06840405834c22c10002c06421823013814c13803001814c01804405816405802c4207200682405403593704682681582680247344383141681140581282),
    (128,0x58b0816800801812427030411800404020001042405c35c16c15c04017026c05444003c33437017017001412037007411407402805433424c45c03c11023c04c52c53412013c420034038524354110054040b3470c26011c66003044c2242441),
    (128,0x2021815401801c43813003802014857061042005834413cb4c11424407064c02834c81416c51406844846425812c35801c23c67051026412812852806401012c21001c02444045021830c22c14823815012c05003800c02844801823406815c3),
    (128,0x2806051025c15005c04813023872014802007033c01003005c24c43405433c43856c07025c14870c13475c07010c07007011c22c65417005400811c12401c00806024c45850414c13c24c00406002032c200060e3c11443022c13c02c0541382)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_7169 : SmallSpan 2 bad2 7169 1024 :=
  small_rounds_sound (xs := [(128,0x4051011c11002853c61c04022c20c21833433c74013824002c10c05830822c03423812432840813800805043401810415c50401800004035c45812412832405806825033c41423044026814836802822c61411c54012031403c34005c2482704),
    (128,0x801c02405490414423c36c10406c05c14410004405c05416c15403c21826c03834c42c13022c03c118038a7013c070030178320110430038120038040614260e7415417401c31415401404c278044134a4862454403ce4c11026004034c00c3),
    (128,0x5832402836411426404034803445013c65001413c42821c51402034021865815c42816c55803032802020c33484005451012015022001003c25c42c50c23015013003413c05001c33405441c65c10c05c06816c34ca1c26804430817092411c1),
    (128,0x3476c06c23801c31402c43456092836c13c74c37446c01021c25482472821451014411001c12814402801c00c22851c74c12442c20c14c00c07420821445832c17411827402c00805843427400411810404040001803405c6580104642685241),
    (128,0x24330158030040c6480c03c15023c03404c52421c20815c35012c40801c15001c00416822405c204044344a6810006801c55c04ca3846824423031824c52c22874416814404071806802c03021431c44c26c35412015403014c12004c03006c1),
    (128,0x5406014c16002c00404c00002844011804002072423813416023403807004042401427436015c67015826005037004825811405802824812894802067401027c32815017825002803031016416856401002004016c67807c14007c0581684),
    (128,0x2874422022c15452c01c44413024402014c34076812006803016053c11413001403c05495443815c23802c44c06811024437056800c35071015c01005436cc1c14044422811c02804c96031830c14410c07040824404034c2602541081182080),
    (128,0x1014812804801002016002000c254e4027c56085015045000c13484011c30c03014003004833c23c57c90811c22423c10803c03871c10411c02412860404442407820001833c46844807815017806417c25001826406ca7c17c13037c07c0180)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_8193 : SmallSpan 2 bad2 8193 1024 :=
  small_rounds_sound (xs := [(128,0x5c20c04060826822444425065c10812c20805c02894410416800404400001812052c03cb18060328440238224254148a4c14015404004c02403c72043806016c26001416876035041404836c11c54852036c03041023876024820c3503281202),
    (128,0x1c564270118220348f7006415026404801802c23031435017892872c15002c06423082011423025c32003836411417401406407821c35c23003823c17814447803c05c07813801c21017801005c354238a4c11c14c04436801c05402c3280),
    (128,0x5402031023c52827050c36022066c21012022816011006002806c00c220040330358d7046c24810c14805c72870c03026c14894845026c03010813004015010805004003c20411c13c51c00403c12413c00007002401837025c55033854823c9),
    (128,0x4440c21c17416417401c00c16400c01832802c35c07414c14434c07400808043441820412c20404870004427811817802c16811806802c04034c36474402425c17882073425c02418022407c13415423407c04008018011408008006034c06c3),
    (128,0x3405012405002493c05044cb4831446011823046446002c35831817091804824445031436162c22027024816581c42c14802c02017005816422001415801405016414456405004063014c43c24413004407083823c91013c11006423813c0380),
    (128,0x1403402833cb3814012454003802034c91865c078128278010150560520210040928164b0c22012802006817c28037886803037477c10c07c04034827c12878023027c04814c84800803018013000413488001c10401c04015020003c24006d1),
    (128,0x5012835804415004407032451c13813c93801c00c04070821832817022806490812c30801442447010411820407000003845c22c24c11814c06415c11805c06403061046482c05413835402847c5142403441241684240440204141783507341),
    (128,0x4023486806022411833418042406013406004007c22493c11c53c07c27c12037c03041803875817c15806c36c07c08022022c27053c91c48014828002012c05831412001404818416c18404804436c054e5821025023833010c37c7101300100)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_9217 : SmallSpan 2 bad2 9217 1024 :=
  small_rounds_sound (xs := [(128,0x7015c01405417005403823414403401024022452033811864054013804002826831007415437400c23042812017422002802c60c17c55426810c06803037401c35414830812cb5403c40803024031c20414826c53010403002421c0000480),
    (128,0x4807c06014c53000c26002c97c14421c10c17c00c01c04418434403c13805810813c00805808838010418420408000004446424888418418401816418406401808807037011047002c18485884c12c04c01423437025c23832414422401415c1),
    (128,0x7cd6815406803421832413c36834812404803411446891823403c24014c76821814001804843c07836026815836045026806012026007c45017825004836092011413031402005805844447803844826c21c31023027c26026c14816c03c3100),
    (128,0x1404c084380028a34244270280140328334180034044170010168544054110054084120238040184040088120128120088070f2806840c01857003c54c26485431c308130340444708068324330a4c01c25423020404831c61c10001c0541300),
    (128,0x1c20c23016883c37813007801c10c04800821c05462c42823c20815830807812814452807800402470003c02445827c95017c27888045005817c11807c05802431043445464c36c18032c144d6c02422c03068844c24432411412407044c1),
    (128,0x7018405c28c37006053428822406835c11825418815c08805401813401802038c05861434016817436804003c03045842021426834cf1c42c27421412011408472c12002c07416027845017405001c36016816006c5101680100504581482580),
    (128,0x4434c21026437c33420c34c12834c01013414423401005437c25070c26414416403814024402013802007c04010c040028054058f5c16c85c00811c35447010807006423030418432431c20401846418c40001c16401c04c16842423014c0300),
    (128,0x8800c01c18c13008c01c06007c60811830804816464c70414800403c20007073811823802472443c14412c34403c07825837ca1806452857811047802c26c250148c5823445006c12c16c03845c52c064414124158024014034364554e346404)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_10241 : SmallSpan 2 bad2 10241 1024 :=
  small_rounds_sound (xs := [(128,0x4c17012407004c04836418023051816401803418015428003403ce4021044854815414805c11425403c15c03c04001412c614020180c5868c42002c18832c03871023036818416802871018401008826033c47413027401c25008818c21450c1),
    (128,0x1017815807801006c02453410c23404064c13824c02824860c12012062000c03c62814023801852807c30814015454000805426446416c06407c35410405402437c10007c03c71c13061c07c23025c43872424844c23017c13004868037c0606),
    (128,0x1833837440413c30404820001442816832801828404817413c27404803801814426829041803075844413c04406812433478816808801429037415105022427406181414c42c02411402402846c35009015829006017485097826006c2581404),
    (128,0x6437c24c11432034834c07c15437c03403866421425c34822023c25871416411403044806403c05c28452008037562c15402c05c10c31c31015c01007022464842842cb8017458007017443020c17000c04100821c12833018431c0081300080),
    (128,0x7403400c16c35812010c02005804037844c12814c00814862808c20806c14416c00418c14408c00404006451c20006439019013449009001c07825c31c66426c25412425407816416446407803002411446c05c12405c04c244730b181342180),
    (128,0x7099077013824825837004436843811803804818441045824804423c16022855813c058080144034760080024214178e2c13441402412c024058a2047434051028416818408423436809051011c57422031001862833428404c37416ca28a341),
    (128,0x3404832021414c01401c47047809012019003042c22003c12c63c04014805c32c04001005877c23c54083030c25417c15c27c05400c16490c01457005c16051c13845c00811c00803016487c10413000407c00004833837026042c4281182280),
    (128,0x804c22801c30417075814c10404c05804020001c24416c364b4014404008411c07075888406c28835434c41832426c17846c07c62c54493012413003433872405414c35408811807836428801433425c22036414c26405445c13415c04033c3)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_11265 : SmallSpan 2 bad2 11265 1024 :=
  small_rounds_sound (xs := [(128,0x3c26838872431425834813cd3c14424806823c02428044411404402c16807002402c05801026c62848020c36018036001018016838001002034071860c24c48027cf3463426822020c16468013410c03408002007d16096805450811852817c7),
    (128,0x4021016c21008822c05c49454014816c14804003856c00c18800c09440825428c27816061c10817800801c08c034d0415400403010006415853002826405035c17021822815c02809017014837009007c0941941180940940500703381482380),
    (128,0x6801c06024864414017864004401836015c58007856003024051446c51822413014c43002401813431807415c47858417408404ce1042032c43425418845403055c36457833411412021403402c34035c26c37822014834c15c12005c04c0780),
    (128,0x4802401024412c04400c390294344a1015824459011009008055819015809426819006802838460c19419419400c060094020150220028234008140468318508090c28134a5008022806890407086828010008007441c23801846812c65c71c1),
    (128,0x7840811c10808418521c004184004018300094638b5423843016432823009465416064842815402807823831811c75c25031802c97814446413827807036405025c03811423807475013c25004823071418c12c28c01407004814423c0241),
    (128,0x6021812401809818018038009807401c51046006c42035434871428022863423c44041413051408016c33416448005413405402011022496c22000c34c21017401003046c01c32c14c12c04023c14c03c03cf0c14480c0401641842640400480),
    (128,0x8807462832020c06838c390a90d2018062000813892823410803408c26020416812816800406012806000009448c02495011c244390250040358e1c13801c02439007c04c24424029011831c64c19004c0441400344144440941982940241802),
    (128,0x6442818432801818402c45041803836c27825417058428845407816c17801425036c02438843818403801418832855021402425c14436415015c05006402402c12043c08812c08801013444804411004408c47020c2203747604881701445700)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_12289 : SmallSpan 2 bad2 12289 1024 :=
  small_rounds_sound (xs := [(128,0x6809016019001c47426001022019093407412007409001008878019838009425403042c17432c04c20c19410c09823c19403c04c12847420814c00801c15c29800411c00406c40007405c0302843507505485641543640301282182842300549),
    (128,0x2806038ca4046851c23827c350a34a5021c18c41c03815c724360138060048d1835007c16847c07024022424c27c31825834017014002414c07001802403017c23005827446031048c19037c18048c01427c05802c46021416811403425c5),
    (128,0x8443811403809812427c73459808429c124164a2409c08412c18401018082c05011005005c14420c21c55c020364144148044064030684168b0c020284060b3847477822010812009473420806047811850413417803400401c3281581000580),
    (128,0x2c63c28c15415895408c00804c23c01c10413030401c00004c16444014824c090140090030248174348098d5c21822823016c29435c13005c01812805886c01801c72c42447416419836407405495c450b80050448470f940382982205141843),
    (128,0x5013c65844025001812411808834012404007033014413003064c04405458821422033c570264c4051418811405822868806c62028c37005445811023053c45800c33411012001003406096478c19868c06813c36013486800c16000c0403082),
    (128,0xc15015c25000c09404814415054404803430812015c02000808427849820417812827800408408439800003402814c59c29c22805478851c28429c19c19c04441c19c01c084158058b4c484070238118378158a380701780700704303242182),
    (128,0x3c58c03014801812813002801807407871c71045c22c46c38c15055c55c18c05c074a8025436c22472431418012c38001406c04846415426405c43801024442c224154124070c2045405032c19431008c82c04433c18442845023c0942482186),
    (128,0x2029c09c11021c43879c00c32011013051002003c43418c55098813408805812c26030c15800c07012c15462c07005431c20816020806823c28810411c10408800001c03c06005416805404c26455452834867434018c24c14824009464c08c1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_13313 : SmallSpan 2 bad2 13313 1024 :=
  small_rounds_sound (xs := [(128,0x2801c23839436c06056411c13c91c064078240794238230424378178078e9403816041c65813805802428409416844431819401802416032c83022405465017024423015003005847016057004416017046004401409c23c584d6815c8680),
    (128,0x5c55c01026432853810c33802c224010120450c6421005492c17070c26412c06405418024832035404436c48010c08006889036442024824420813062832010802004814400416064809010409002823420001c35c19c68013415c03408006c9),
    (128,0x7c50405800006033c21c0543702a449803c13033c0a038827015424029c17009c0182880601540401282600848400482301281180280300481a004805c6a408069068818051425c38807875449474853831412437c15c21404457c034c5075c1),
    (128,0x7065812405802c83c65854025023019013007c740190040050114084458a5004c24419103439424404c18864c01c49416059402011003427012007003050c25832083416817816803400c07800826049c48412c154c2c0840080703981581980),
    (128,0x80640a402000416c04825020408038474410004404815003843424808027424c62813418c23402808007414056c31c17401c05c15848c03895c06866ca1836c230438258f5864048025836c11823817056c0986380181712180800403241143),
    (128,0x9832444c19821424814c04803879818849801416897c47c11407c05c69c39818812c38809802428833820c39c27c32411012402c23801009c08825c10c25c02c13c958d7422c0a020c12038807410c07407c0a003c16424832023c06c2a41641),
    (128,0x5843873050c11c30c03410829026013406003c70812490809012c09440419000403040001c18402c66801c05444c47c51833c29436c75818853033c15803c02875431827469422454027c4302282181542941884180281940280400540300482),
    (128,0x5c2803a02a4374aa01382a005c1a83a018c15c08c0a00180444801380800241a40642104240a818c2a8038a1426415826c13016403006c01408c0580406401502400442783a0c1022022c45010c344110150010044060358b4c12004c0342780)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_14337 : SmallSpan 2 bad2 14337 1024 :=
  small_rounds_sound (xs := [(128,0x9408830c17c12c07c00c01862844443c25c12075c00812025c58810808807c32013c02002838480408c52457420003437c2442540741282740a044417c144038430c7c050130850028034040d1c15c31c0a037869c14053838c39c01838c4a02),
    (128,0x2873c07836806045c61812823028421805434c32817822803018404017c5300542400a0c4c298b7805417035401417cb4c14811404804c09428425066013831029416009408412c97018078402417002401002042c23816803809417c23c3345),
    (128,0x7404019c14006411019c01006408c0201a028c30c2200604501a01440a005000c01c34c1a014c0405486a00081a420803403c41c20418c0040a41000801448a405458006011c0600a8068318338640b2078459027053c2144682303901182900),
    (128,0x5404402801c17451c04816c3a0650148050064564094d7413837407c22494c89815c39807446c07c18cb3821817c0180644a055c21433813032419c33808c42405c95041425c03026439c21c51417421402033003449c09c2402741605410102),
    (128,0x10180da8024110024070338278074660179aa083816003800c16c62c11c50c02032c01865445057015c30819097002020804444847c30412017892000402835c10005c02454433477444837c15427c02829846094422066435411c2281441),
    (128,0x9c28c04c53c34042078036029c17837067049c0601303600583a448023c11813c04c4282180781801780582281800280402409301702581681300680580701a83700400a832c4a41140a404c2482a41205a82541a405404c1480782a814c0a80),
    (128,0x9401406445842033015043005c17073441025c03c64c74022021016431008824015034002010c23435822009c46420c18800c05025804418036412084400816400805852c25000416c10403400006c02c08048001c18c26069c11c09c03048c1),
    (128,0x7015c2680a827006898d05c14835c0901a802813429001c12801c0ac1341482340ac09439447c25405024816c43467c14807c03835005c464228a9419439407091802426403821438987425051042416c23817412407403806c19416c0608880)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_15361 : SmallSpan 2 bad2 15361 1024 :=
  small_rounds_sound (xs := [(128,0x8027815807806046810c36808012421016478004811004804c12400c22044c08443c43822c2a440c15067043810c03802c12033488432c0646081a436015c40802026008420417c5887201040200589840000a41702a403c16452459c83c01c3),
    (128,0x3402c01c14c15004c01c04866402466c2982741a5288140a7409818809807078c46c03864c52835848029823c21812452878011808009813c04036849802815832804c48c21424843017834028c13008c0141792a0e7481409c14c39c0400682),
    (128,0x9011422403c79005d28561413801401c5302ac334aa829437093014443007456c2a810c3ac2101a801005046c07c3941ac1940201286ac04012004003430c07c20825038814428806430817c10803429c67c00415020404400003414c26c32c1),
    (128,0x3c23446013c958e4446001c33c1289484a453c0a03282343ac61c22064437819032811c17801c02809c9681a01a85a00680340701441542440700900ac5144a01182541489a005025401814801806465012425009022c67c5a41382a4024144f),
    (128,0x1406014876007865442c42434018019838004004834c37041012427065431007839822415802404c26827854819814800c16819806800c05404c078048c3812c13800817012c07000809c28012020419058009c10409c0602200000a8f704a04),
    (128,0x1c22c23054c3441a833412c14402c034030a1c05819865807c23c45014c1a824c0500a807c18817438807c05466413c3a80ac2640604181448742ac1180ac0ac1282941485ac03c19403c07402806c07857071c73c6803301602141705300484),
    (128,0x4808425406087005019c05002408408441414451403819021c52873803022039014c89003c93018433009461019031002026403444c55c30c28426c32012c49020c12000c08410825c24018404001c30819000805c16c06440415c0040342000),
    (128,0x983b408477026037815457802837013c270098248f44d8c16028c03c13069811c23c03439806465441c16001c09c44432803426835c36c81835073418c23405434067035c26824418c14406475c18c05c0681180702887680143481489541502)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_16385 : SmallSpan 2 bad2 16385 1024 :=
  small_rounds_sound (xs := [(128,0x30188114088030094064a347a406856c1243741ac46c06027404091013847076011006002474830c22412c3240941204605383940482285ac20c08022c2481580480486ac00818002c13810803802c0540041202284681040680207201000200),
    (128,0x8439011c29003422c24427433056c21c12c13412c01c06c13406c0440a008412467c4741840740a026cf3045811825805014c0a01884500283a003c3744707180245642546104282a433c27c29436412811422806403c07c1882a429427c0786),
    (128,0xb01b42acd5c1b005c0241b41647b402401415411407c77d35405017025003816442031023804c67010c3845101700100747a052029c19c39c01c47453444032010c12890c02000829c2903947641a466401c30809c14014434009c0040a04000),
    (128,0x348540a40704882185604682a8368b283a82881681ac4680880a81490a80a821c22821843c14442061c13c01c0281b04a80701280700910342803982544b44601341b03340600980384442ac15c3507181ac0180b02440801143346b01800b00),
    (128,0x1404853019c9403a01300a00102b486402430c32059005451019447434841002424c4384401409a442414002407426020c1483ac65c70c06017416008849427404820812037079410809402c14800413812c03800405424c13450002014c0200),
    (128,0x8c1b83b016418c0640b0084f1c14c43052c11c02c0341947b40b81340b804419c05034c34405838932cb5c06c23047434054c25026c11816c09044c11804c0501580104687500741a8774064340a1422818412805905468403c11413c0642a02),
    (128,0x3ca142383a822412c628a141240140683a804813033825c14805c060a1022038c23813028011013801008008c06813002020c26809c51c46447820c12010c03440822004037812867010817800807009c4646041980040b0200038a401845400),
    (128,0x740542580a864c08813c3880283540a01804245683a00749a441c23c2a432828c6b071c12061c03c13432816813c0680280183943a41603a408829d3484801848800a42340881702602181880180a41701941700a407819407806004403465c3)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_17409 : SmallSpan 2 bad2 17409 1024 :=
  small_rounds_sound (xs := [(128,0x3017c0102741300740b429024c5205101b41642b401009009c2242b40604641b81691b806402400c12049c0a460c03084876033c58062853830818842c22030806024c36850413822c16010406002c03810003804c2201509200741307581882),
    (128,0x80a9811c1980781b461c02c17802c01833c53414c44426413406401442844c76c444184370aac24404c35033c4181ac19c5ac01806c340c4c25c0841502840ac14c13034c0ac07c350128184b2805006c0141b84302b01140b0044a3c07897c1),
    (128,0x3831402408008827016007005433031c5102881781481780880101480100381a4088a5c13805c0202300541501a425005400c02010826824c6200549344081a400806814031c30416800408010004c88c28004023437c61c28c17828c05c4400),
    (128,0x6c1b424c18846c05424c0b41580b409025417c05407411c1b401c0740306a04b81900b803c1183280bc13c0bc06047c9347881806880a0360f58a34188434024318044d505603143a028031c6104685442242406a01142602441a00440241141),
    (128,0x1016c0a807431004852c43479802426433cbac374294d2410c12402477410c07406429c34015c88436044009036411c50809c2640186ac04838429c10409c02c12020009012c09005832018402007c34812074806c2601b01600582bc4b001c3),
    (128,0x8022c09405555c45853416438012463402848004c4782a8470164260930a7009837816411806407804c3104a835039825c26c47472821429813039805c12815022805c04c0910a801403c25016064045815005801023c0301bc79829053006c1),
    (128,0x602b40884a02482101b41100601a01b40a006000c2381802480301380300b810c0542800b80609bc15c12005c0bc0080a0a2c45400411c3040a000003c940388054970450b6822c31c23c63434028039856814881c14016804001c0a859412c1),
    (128,0x4c13446c21c14c01c0581b048409015809002815406c03432809153c1684742b033c018288c3427c18847411817c0180740340b44143604b01545b009c18833846829c0142885b43901681b43680900140bc44412404403838805c75c4b42b41)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_18433 : SmallSpan 2 bad2 18433 1024 :=
  small_rounds_sound (xs := [(128,0x6446c2a402419072400c0980a846c04023842c38420817436436870808412858404001862c2a81040a806427c20007412c17405847c12c07c0981200640381980380a816033c4345a8048158348054db056c36024c2903887543842601582600),
    (128,0x3406c6406b82bc3585181bc3a01b81180b80a0028344180abc2bc2440245942642142bc1bc1bc0701641bc06407002809404c21408457815833c74c17804c05c14866454d05c03c13013c010124330058110058070a3850c2a842c4242a41982),
    (128,0xac14052020c1ac00c04813003805034805c3946081200080a05bc6a470415420401c3000344501b025005415c0a0b802540403b01782a04801b008003437811c1780785a011c0a0060a4011834003422c070494194494044344f341644182284),
    (128,0x3c2a81280a805811446cb541580540593b883c01818421806c19032433416c0340841104788bc8840902ac41422424437c29014849005451402413047c14422409c17c09c07074413834404830c3649101203100ac27853ca5043820c2482302),
    (128,0x805466448c10418c0285186040bc22c26c10006c040bbc1c02bc02c1c02ac72012c0200c01c01284c00c0038164238058498198b980a41840641741a407406404806c41c22457c18c17c04c21c18c01c0282602a5f5074c1a825826014c0600),
    (128,0xad1b01680b004413c48822824409427846431412818812801409408803c3b006425033861024c23026410c364040c4c11014c03013c11003c03005475c1c055015825c0242500a900c15817805800c0240941b828c54859406c3081b812c3b80),
    (128,0x4800405430001c32c4ac49c16019c03445026007035427c91c25013065009c34035415c11c15c0540c081c0701786700901783ac22c19002c03424009c1748ac17829c0246ac0284443781340780181207682b86180c07883b02442283681943),
    (128,0xbc25405803414853408c0c43bc1142a40c02bc060b7c41418431406c1c00241a836c0c41240c40ac6102842442981a821c510198010084144028aa808400c27c27867417053820c17400c07c10824823017c0300201081380080200389886041)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_19457 : SmallSpan 2 bad2 19457 1024 :=
  small_rounds_sound (xs := [(128,0x2c12013c52002c06c2585382a01b428c56c1a006c0a45380940b40b848c1b428c03c44822831c2584743b414818c4480b401c0b83a8c6417423c3b82640842583741281740b82b802808403c21824c0a85b817c16067c0b801809c73423c0541),
    (128,0x6802449c13c34c79449c0643302b461015845033c21002433016420c23c13003c04046415026400c16c58819420c02418802405c19415009405c0b869445810805807826c40413844882030401867818c4000c47780546401202608383400b43),
    (128,0xc029c41c19475425011c0500c012c2183884c00703c412c15402c0c4078c3424011824006849c27ca2843417011817003409c01808828857831046456838819028803043871427822c6848901282682781900780884281140280681ac05c41c7),
    (128,0x384a422401023086cab41a416c2a40b401003469812039806c10c25934416c0440bc40c1a090c0202b803823ce1c42c5983081201080381405200041380040c44000982bc24819c57c2681480680981bc05c7404980885bc15537c0489bc0502),
    (128,0x6c6a01283a003c48d02451c19871c06437c5b034812824805841832066043c3544281a45b028c2280182c077c46418c1b018c0640180b007424c01433c13422437413c074054d341347340b4360058154024214158014058b7c16c37c0241506),
    (128,0xa803c08844c10c04c02c4241c40240502c80081583ac4641080640501547041ac2500582040203b47ac1000ac08825807014d02c2202700746881a474012018802004009422c0484802a03ac1941b0f940ac01c38013817803808004834c4345),
    (128,0x4444015404001815c034198a180703340902104805b81bc3443901b809001429c4304784a84701505700141acc58ebc1140bc06832804417833031c7440244287882bc09c26827821018813028801009c06817800c23c2680a06a81801300800),
    (128,0x202440b013021c4081b000802013016c13002000406c00008444053805c5482b427c4982743a428c1b41481b408c0980480a403446827425037c32c31c16815436801c09c66495027402c27c25c38415015425008402c07c14026005c27c08c9)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_20481 : SmallSpan 2 bad2 20481 1024 :=
  small_rounds_sound (xs := [(128,0x2806c058430650f1816891804c27443c214364274c7c7a024c13423c15434c0a013c0a0064034034714124214058260280a7428c55412415405816002407405800c3941101b031009402c66538882030c26c3788a01442b020c1a000c0b86441),
    (128,0x501bc25c2641500640703bc12c2bc05c1308a072015c02002c138340170a2c0c444002c9883ac4a80382645546700c84c023819c23808821c2803ac3c014839c11c1c001c09c06c3880ac2802c41781c40c41ac1780ac0c40480281c81800c80),
    (128,0x9837031405494c8281442280684903102702982244441922b84701440700981b831003c39809010c2900504205a85b823013c20c168a300b810c0b806473c08062416812400814c16804c0080780b81881041880b80a81040a802c3801000800),
    (128,0x6c13891c2b026c0b874813c7344b01480b008c36831c04c73065031839067c42c26036828c24031442c19852c01826808c15016025008c02461812843054011804003415c260088634060f6ca5c16855c08413c57c1ac8840b417c0b40141282),
    (128,0x583942448c02b896032419416c5940240c00582101485100c43540c015c7581601c00600580742c830c1c420c0c4a741383740202cc3c41081c82080c404402010413820402000006537c2c80cc1381cc09417c13807c09408418c4840482684),
    (128,0x3c5946b834845863818493807029c22831c12cb1c0b82a807019c0a8bcc7700183b81945a83c05b80482585144281182348481280480a8218178218050a944848bc1a81bc0781104a805447806c18c76c0c859433c1c034c11413c01404c0543),
    (128,0xc1487301a410c0a40300700b445856832410812402c42040804c2a436c70416446824c10404c02475840009016819007ca748680782b42883a412023c6781a40780b41201500200b409c42c1641a856402c0880401581284580400a83207382),
    (128,0x940c42543502ac0cc4342c41180c40305500104401341400602b03340c82142283541906601c81540c80600cc27c35c11405c08c1b00707cc08c0280102c097c29824422443038861019817c19801007037c0bcd4404c4b01243756a42b00702)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_21505 : SmallSpan 2 bad2 21505 1024 :=
  small_rounds_sound (xs := [(128,0x2020815800801c44429c004120104059000020044038230058b7c4bc27411c3740381c454838443808c3ac4ac2bc07c31c2a037c6ac1482ac02c8c021c17c26c28c11c08c0289c004807c06c1a009422c26c0841c018403432c1c002c08c4706),
    (128,0x280181701180449481700480884c48b403434c3a838047c72431429016c3ac73429001414c21403c13412423403c0a804c1b81bc5b804c06c07c80c32401018021008814449c33048800c2801ac56417448000c16400c09c2082b493035817c5),
    (128,0x984c81906c80682d03c813842c2201c802006817835c3a41680a404028042c0d019c7d00284642401582982781400780a436405c15809813815c03809801c0387802a42a85703b41948b40b43800a414833c494da40144702182281344b42482),
    (128,0x5402819402807c47056005c1a475c01014c5303c01100c00c44c8574098c7c360fac02433022054403c37d04c40c0a45301242a01c843003c2a002417c12400803c17c03c004170244bc83040749c41701000700c402037114c12c34c0c82a43),
    (128,0x9c25c61c1741a827401c02c39c18c41839419c0940481404a802c24807c3bc4ac41822c16c22c094468464a7c21818436c18c21807c16c07c01048c15438c094350c341401142400340840444ac1542ac01415c3bc1681140680bc0c03941647),
    (128,0xd01101240100d00b404c08c79020c2643543bc74447820c19010c088308290054278178aacd081780080b41540641041b400406400005814422002c55803018803008004401c3a4964bb8b606b82381d09a078c5380b811c2b806c4742145845),
    (128,0x5c21c028338088d5812455805c16404c5c415c0c402827807caa429831823c4483281a41c83a40280180703ace982482a87289b01882c82481b00480702881980880c81c094c3141c80140cc2b43700ac82423413c1340cc11023c0b42cc00c3),
    (128,0x802409532040419857c33c10403c0bc24c30003cc5041c5843203bc1186a034c2bc0984ac2c037c14c18424c07c0486ac12012c2200ac098394a584840c012c1c00a00c442c098240238350168a5c39815009804011c2680382400783b041c1)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_22529 : SmallSpan 2 bad2 22529 1024 :=
  small_rounds_sound (xs := [(128,0xb849426c24021428443419413c99403404001415016c05001406834c97c16037c0a813c5102281a80280b828425418c11018c0540680100840303647b803c42875c16005c0bc42430c1205302b8a0c0b957c4a02440242301386081a01300a00),
    (128,0x38c301902300641c81581c806404405809c3cc36019006001c22c4380b41882b40d039451c1d038019c11c09c08002c3880a83d02d02cc05c6b423c7144d01d01d00481789d002c14802c0b40a801817c46c3943180403544284104503342712),
    (128,0x243481b474804491407036c51c63423c29022428835853419833403c19002411013c01002406c4701a41982a407008804c1c425840c14c00c0904c41980c40384543c42081308080b016c2583041b00040903000c406c0383541200540582c82),
    (128,0x2c1ac28437022c0cd45c4ac17c1ac04027007c01c28421845014854011c15001c04008862833818403806811839075826809835c2484282581a89580bc17835c1641bc06405c018028098168b980646546704104b057819067804c41423c3343),
    (128,0x5407c00c1243c496810c06809c1a526015c19c05c0600d00301d42080241300240041d41505d40040549a81b81000b80a803c09431c57c42037414c3247ac47407042c3a03942202bc54c28447867c32019412002c24c0940384503a01403a00),
    (128,0x901c4070a2c19002c0181743801ac8180504800246881b439c5742880a8c342685142741c837407d5402341283141b41340b40140400c82a836042826c2501102500c812810c3280c804c61011c76c0a81100a80a847c20c2cc1541cc09457c1),
    (128,0x7018012028007000401c4000905b032016c3346881200880383542643b02c033019823007c9540783b003826c0981441c024409805063812c46416023807096405c7c006011c0600a874057802c3803cc6d0cd47902c42b0148a7c82c2b00c41),
    (128,0xd405812805808416428c0104840483d0e6415c06409863063487832431413c31404c4b8ac064811c6480ac33422421023c27818877806c83402411003c19812409803c00c2645884ac18034c20c1ac00c02030827025444c18029c80814c0080)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_23553 : SmallSpan 2 bad2 23553 1024 :=
  small_rounds_sound (xs := [(128,0xbcd8409c18c17428c09c02009444c2b40b847411857c44c17404c02c11c340368b2c0cc1cc2cc0284a04c081c2a81184cc1807a801c1cc01c058e382401b81501b804003815003809405837c1a02d42d427c0182ac5a018c2a00d41d40281180),
    (128,0x8805015435001002447c7684a409c26c250c38ac425429c10c19c06c1c410c0c406c05c3406a07540c840812429c46820805c23012410412403006800405c040d6470003c29c3a824054c4b433c19453c0649a80743c819c2c80cc48c2b42841),
    (128,0xbc2848580602641405546a43640601344600bc02c280460c3caa423062c11812c0c04a41180a40343d49481b01803b004805c64ca504142c01342c00883b0b802743141283341402140503340245882401800400102846c01741881740c00280),
    (128,0xd840c0347082203781b827804c2081d43080645ac0b810414c1040b800004c0d42d42982201803702d41200d40d41980644507d40802d81301700300d80801ac28008864423825411c2540ac1441bc3440ac09001c18813808801c06c0581b04),
    (128,0x5011443c5182500ac6ac77026831819431802817015c3700280cc47065826823449426437c15815c25807c048394114168014094034340b5915c06418c2640b841022424818414808c1cc08401008c034098da472400c23c1ac34c3d443c00c1),
    (128,0xc025c0a406808c73c0600706c018447447c1c007c0946cc7ace201c442009c49094048432c2185743b435044c28461c32c1842c434c12c04c07428412848405c5b41503b407411c19c21c0740a807c4448c413829c1183c405849c0381400380),
    (128,0x340c05102282803401981400544281980280903dc0100a41802a40bc1c04507501bc050080160b0c17418007400c0b00901c034436849003c4081a4b302242080c025417c4041241540240040c0030034800084588b5c24406822c43c2a415c1),
    (128,0x701ac21c14417004401c0ac1380ac0183b49582801985800cc16c2144208cc04051826c15806c0483602a003891812c18052c0180600710505482bc3ac2246d012849c8dc4d00a8eac1bc2480a88ac0403141bc1305bc0140dc3341744982402)]) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem s2_24577 : SmallSpan 2 bad2 24577 1006 :=
  small_rounds_sound (xs := [(128,0x3c234024060ec41b85b420c1c400c0c840823c0c83b41249940081b40080841783a81041840040a80000704c818c0c803843032013c930878120078050aac4448302703accc81b82383301c80300a04b81485b807026c41c2747382442145406),
    (128,0xb01183283382b008429c48c34013815023804008402829417409405011805c4b875008c13878c0280b43845583a85c43c441429c27025c3b427c31419441409c1700a07b409c05805c2c407c21023c37856814825c11016801005c04817c0480),
    (128,0xd01348540a41d00a402c41c54403c26c11868815c26c03c18803c02475c17455c0d4184d601201d40200600487285945a43d812c2d80d817c26861c3d80c032c17c1a427c02c054f7cd1c22844c1a414c02071c1a401c0d09c00946585503943),
    (128,0x140ac0a0290254d881341880102901340900782cc2a00c491012816c5280100cc0b81d04780244b80d86d04bc4d455020c1c0dcc15c50c0501cc0500884205ac1bc30814c6ac0d02080242302a43041d01542d00040240301bc1000bc03003c3),
    (128,0x8c17815847808c0a0338278c1c1442d48c841c0542381441a80440380541d075408cba00144c837019841828037006c36432c2344c821816035812c11802c0580c806428015468007846c0343982641601a036006409816c6980141a46342ac1),
    (128,0xdc2701d807002410c27cc3412403405c1480dc00c05c0e006807853c16412036403c00807c1c443470417c0040a07000202b428437841c4a05d49b41201b403847532004ca8426064c1c425483024c0544841c418c2c40840300645805ac7443),
    (128,0xa884c07444864c7d01bc3d002837c0402382503144708182dc53814013802821814001805029c2bc1143281d42bc09c12809c0387d41500d40741943684d83740141d411403c4e04d40942b02d82dc38c2d82941683940b01d802428c0b00100),
    (110,0x742c801c55412034417415407404405c3b81a449823c1b803c08838c78002019812006c1cc09805c16c05c08826822c27c46011c37c76816006802c1946880a412c0a40bc47c32844c25c61c15041c04034c1)]) (by decide +kernel)
private theorem small2 : SmallSpan 2 bad2 1 25582 :=
  (small_join (small_join (small_join (small_join s2_1 (small_join s2_1025 s2_2049)) (small_join s2_3073 (small_join s2_4097 s2_5121))) (small_join (small_join s2_6145 (small_join s2_7169 s2_8193)) (small_join s2_9217 (small_join s2_10241 s2_11265)))) (small_join (small_join (small_join s2_12289 (small_join s2_13313 s2_14337)) (small_join s2_15361 (small_join s2_16385 s2_17409))) (small_join (small_join s2_18433 (small_join s2_19457 s2_20481)) (small_join (small_join s2_21505 s2_22529) (small_join s2_23553 s2_24577)))))
end SurgeMO322271
theorem OMA.solution : OMA.R_mo_322271_R1.H2 := by
  intro i n hn hu hm hf hr
  apply SurgeMO322271.eliminate
  simp only [pow_two] at hu hr
  fin_cases i
  · exact SurgeMO322271.solve_case SurgeMO322271.small0 SurgeMO322271.hs0_0 hn hu hm hf hr
  · exact SurgeMO322271.solve_case SurgeMO322271.small1 SurgeMO322271.hs1_0 hn hu hm hf hr
  · exact SurgeMO322271.solve_case SurgeMO322271.small2 SurgeMO322271.hs2_0 hn hu hm hf hr
