import OMAReductions.R_oeis_a399721_R2

/- Structural facts about the leading digit are taken from the merged
   reductions/oeis-a399721.R2.lean, Apache-2.0.

   For each starting value i+1 the finite certificate supplies a ten-bit
   duration. After that many steps the orbit is either at a target or at
   a smaller positive value in the same basin modulo five. The endpoint
   checks suffice by strong induction on the starting value. No upper
   bound on the intermediate orbit values is assumed.

   To evaluate one step, strip large leading Lucas digits while accumulating
   their shifted weights. Below 1364 a second checked table gives the
   remaining shifted weight plus one, or zero for a forbidden digit tail.
   Both tables are packed least-significant field first. -/
open OMA.S_oeis_a399721
open OMA.R_oeis_a399721_R2

private theorem lucas_pos_pair (i : ℕ) : 0 < (lucasPair i).1 ∧ 0 < (lucasPair i).2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [lucasPair]
    exact ⟨ih.2, Nat.add_pos_left ih.1 _⟩

private theorem lucas_pos (i : ℕ) : 0 < lucas i := (lucas_pos_pair i).1

private theorem lucas_rec (i : ℕ) : lucas (i + 2) = lucas (i + 1) + lucas i := by
  simp only [lucas, lucasPair]
  omega

private theorem lucas_lt_succ {i : ℕ} (hi : 1 ≤ i) : lucas i < lucas (i + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
  rw [lucas_rec]
  exact Nat.lt_add_of_pos_right (lucas_pos _)

private theorem lucas_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : lucas i ≤ lucas j := by
  have hmono : StrictMono (fun a : ℕ => lucas (a+1)) :=
    strictMono_nat_of_lt_succ (fun a => lucas_lt_succ (by omega : 1 ≤ a+1))
  have h := hmono.monotone (show i-1 ≤ j-1 by omega)
  simpa only [show i-1+1=i by omega, show j-1+1=j by omega] using h

private theorem lucas_ge_pow (i : ℕ) (hi : 2 ≤ i) : 2 ^ (i/2) ≤ lucas i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi4 : i < 4
    · interval_cases i <;> decide
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i=j+2 := ⟨i-2, by omega⟩
      have hpow := ih j (by omega) (by omega)
      have hmono := lucas_mono (by omega : 1 ≤ j) (show j ≤ j+1 by omega)
      rw [show (j+2)/2=j/2+1 by omega, pow_succ, lucas_rec]
      omega

private theorem lucas_index_le {i m : ℕ} (hm : 3 ≤ m) (h : lucas i ≤ m) :
    i ≤ 2*m.log2+1 := by
  by_cases hi : i < 2
  · omega
  have h' : i/2 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr ((lucas_ge_pow i (by omega)).trans h)
  omega

private def leader (m : ℕ) : ℕ :=
  Nat.findGreatest (fun i : ℕ => lucas i ≤ m) (2*m.log2+1)

private theorem leader_spec {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ leader m ∧ lucas (leader m) ≤ m ∧ m < lucas (leader m+1) := by
  have hL : lucas 2 ≤ m := by change 3 ≤ m; exact hm
  have h₂ := lucas_index_le hm hL
  refine ⟨Nat.le_findGreatest h₂ hL, Nat.findGreatest_spec (P := fun i : ℕ => lucas i ≤ m) h₂ hL, ?_⟩
  by_contra! h
  have hu := Nat.le_findGreatest (P := fun i : ℕ => lucas i ≤ m) (lucas_index_le hm h) h
  change leader m+1 ≤ leader m at hu
  omega

private theorem leader_eq {i m : ℕ} (hi : 2 ≤ i) (hm : lucas i ≤ m)
    (hnext : m < lucas (i+1)) : leader m=i := by
  have h3 := (lucas_mono (by decide : 1 ≤ 2) hi).trans hm
  change 3 ≤ m at h3
  have hic : i ≤ leader m := Nat.le_findGreatest (lucas_index_le h3 hm) hm
  apply le_antisymm _ hic
  by_contra! hbad
  have hh := (leader_spec h3).2.1
  have hmono := lucas_mono (by omega : 1 ≤ i+1) (by omega : i+1 ≤ leader m)
  exact (not_le_of_gt hnext) (hmono.trans hh)

private theorem fuel_eq : ∀ f m : ℕ, m ≤ f → ∀ g, m ≤ g →
    greedyIndices f m = greedyIndices g m
  | 0, m, hf, g, _ => by
    obtain rfl : m = 0 := by omega
    cases g <;> rfl
  | f+1, 0, _, g, _ => by cases g <;> rfl
  | f+1, 1, _, g+1, _ => rfl
  | f+1, 2, _, g+1, _ => rfl
  | f+1, m+3, hf, g+1, hg => by
    let k := leader (m+3)
    change k :: greedyIndices f (m+3-lucas k) = k :: greedyIndices g (m+3-lucas k)
    have hp := lucas_pos k
    rw [fuel_eq f _ (by omega) g (by omega)]

private theorem digits_cons {n k : ℕ} (hk : 4 ≤ k)
    (hL : lucas k ≤ n) (hR : n < lucas (k+1)) :
    indices n = k :: indices (n - lucas k) := by
  have h3 := lucas_mono (by decide : 1 ≤ 2) (show 2 ≤ k by omega)
  change 3 ≤ lucas k at h3
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  change leader (m+3) :: greedyIndices (m+2) (m+3-lucas (leader (m+3))) = _
  rw [leader_eq (by omega) hL hR]
  exact congrArg (List.cons k) (fuel_eq _ _ (by omega) _ le_rfl)

private def finish (n a d : ℕ) : ℕ :=
  if 0 ∈ indices n ∨ (1 ∈ indices n ∧ 3 ∈ indices n) then d
  else a + (((indices n).map (·-1)).map lucas).sum

private theorem finish_strip {n k : ℕ} (a d : ℕ) (hk : 4 ≤ k)
    (hL : lucas k ≤ n) (hR : n < lucas (k+1)) :
    finish n a d = finish (n-lucas k) (a+lucas (k-1)) d := by
  unfold finish
  rw [digits_cons hk hL hR]
  simp only [List.mem_cons, show 0 ≠ k by omega, show 1 ≠ k by omega, show 3 ≠ k by omega,
    false_or, List.map_cons, List.sum_cons, Nat.add_assoc]

private def low (n a d : ℕ) : ℕ :=
  if n = 0 then a else if n = 1 then a+2 else if n = 3 then a+1
  else if n = 4 then a+3 else d

private theorem low_ok {n : ℕ} (hn : n < 7) (a d : ℕ) : low n a d = finish n a d := by
  interval_cases n <;> rfl

private def scan (lowPart : ℕ → ℕ → ℕ → ℕ) (offset : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, a, d => lowPart n a d
  | h+1, n, a, d =>
    let k := h+offset
    if n < lucas k then scan lowPart offset h n a d
    else scan lowPart offset h (n-lucas k) (a+lucas (k-1)) d

private theorem scan_ok {b : ℕ} (hb : 4 ≤ b) {lowPart : ℕ → ℕ → ℕ → ℕ}
    (hbase : ∀ n a d, n < lucas b → lowPart n a d = finish n a d)
    (h n a d : ℕ) (hn : n < lucas (h+b)) : scan lowPart b h n a d = finish n a d := by
  induction h generalizing n a with
  | zero => exact hbase n a d (by simpa using hn)
  | succ h ih =>
    let k := h+b
    have hk : 4 ≤ k := by dsimp [k]; omega
    have ht : n < lucas (k+1) := by simpa [k, Nat.succ_add] using hn
    change (if n < lucas k then _ else _) = _
    split_ifs with hl
    · exact ih _ _ hl
    · rw [finish_strip a d hk (by omega) ht]
      apply ih
      have he : lucas (k+1) = lucas k + lucas (k-1) := by
        rw [show k+1 = (k-1)+2 by omega, lucas_rec, show k-1+1=k by omega]
      have hm := lucas_mono (show 1 ≤ k-1 by omega) (show k-1 ≤ k by omega)
      change n - lucas k < lucas k
      omega

private def every (p : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => every p start t && p (start+t)

private theorem every_ok {p : ℕ → Bool} {a k : ℕ} (h : every p a k = true) :
    ∀ n, a ≤ n → n < a+k → p n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp h
    intro n hn hlt
    by_cases e : n = a+k
    · exact e ▸ he
    · exact ih hb n hn (by omega)

private def Block (p : ℕ → Bool) (a b : ℕ) := ∀ n, a ≤ n → n < b → p n = true

private theorem joinBlocks {p : ℕ → Bool} {a b c : ℕ}
    (h : Block p a b) (j : Block p b c) : Block p a c :=
  fun n hn ht ↦ if e : n < b then h n hn e else j n (by omega) ht

private theorem coversZero {p : ℕ → Bool} {b : ℕ} (h : Block p 0 b) :
    ∀ n < b, p n = true := fun n hn ↦ h n (Nat.zero_le _) hn

private def selectWord (cut : ℕ) (l r : ℕ → ℕ) (i : ℕ) :=
  if i < cut then l i else r i

private def digitWordWords : ℕ → ℕ :=
  (selectWord 5 (selectWord 2 (selectWord 1 (fun _ ↦ 0x1404e0004f134000004c1280012c4911c001204600000114430004410840000410fc000003e0f0000f43b000000e838000390dc35000360d000000330c4000c8300b8000bc2d000000b02a0002b0a400000280980009c2508c0009022000000841f00020078000001d06c000701a060000641700000058140001504c1100012040000000f034000380c0000002c090000a020060000701400000040080000c01)
    (fun _ ↦ 0x9f274000009c2680026c990000026096000972549300094248000009123c002408e230002348b00000228880008921c000008621000214832040020880000001fc7d0007e1f07a0007b1e400000781d8001dc75000001d072000731c46f000701b8000006d1ac001b06a000001a46700068198640006518c0000062180001845f174001785c0000016c590005a160000005715400158541480014c5100000))
    (selectWord 3 (fun _ ↦ 0x3b4003b8ec3a8003ace9000003a0e6000e739400000e43880038ce137c00380de00000374db000dc368d8000d935c00000d635000354d300000348d0000d133ccd000ce33000000cb32400328c80000031cc5000c6310c2000c330400000c02f8002fcbd2ec002f0ba000002e4b7000b82d800000b52cc002d0b22c0002c4af000002b8ac000ad2aca9000aa2a000000a729400298a40000028ca1000a22809e)
    (selectWord 4 (fun _ ↦ 0x4f93c000004ed390013a4e136001374d400001344c8004cd31000004c12e0012f4b52b0012c4a8000012949c004a126490004952300000489200012147c000011e470004751b46400469180000045d1500116450000011344400449104380043d0d000004310a0010b4250700108418000010540c004110200000404ff001003f8fc000fd3ec00000fa3e0003e4f73d4003d8f4000003ccf1000f23c000000ef)
    (fun _ ↦ 0x18d62d890018a620000018761400619846080060d81000006017e0017f5f4000017c5e8005ed795dc005e176000005d573001745c970001715bc000016e5b0005b56b000005a9680016959d6500166590000016358400589600000057d5d0015e5715a0015b56400001585580055d5554c0055152000005454f00150538000014d52c005314a520005254700000519440014550d4100142500000013f4f400))))
    (selectWord 8 (selectWord 6 (fun _ ↦ 0x76c00001da76000765d775400759d40000074dd1001d2741ce001cf73400001cc7280072dc900000721c6001c7715c3001c470800001c16fc00701be6f0006f5bb000006e9b8001b96dc00001b66d0006d5b36c4006c9b0000006bdad001ae6b000001ab6a4006a9a86980069da500000691a2001a36859f001a0678000019d66c006719a000006659700198659940019564c0000192640006458f000006398c)
    (selectWord 7 (fun _ ↦ 0x22a8a0008a6270000089a240022588e2100222880000021f8740087a1c8680086e1900000862160021785400002148480084e1183c008420e000008360b0020c828000020981c008220681000816030000080a00002017fdfd001fe7f000001fb7e4007e9f8000007ddf5001f67d1f2001f37c400001f07b8007bded7ac007b1ea000007a5e7001e879800001e578c00791e278000785df00000779dc001dd)
    (fun _ ↦ 0x9e0009e677000009da74002759cc00002729c0009c66f9b4009ba6c000009ae690026a9a2660026799400002649880098e61000009825e0025f9765b0025c968000025995c009625600000956530025494a500025193c000024e930009364b9240092a480000091e450024691000002439040090a408f8008fe3d000008f23a0023b8e637002388d800002358cc008d232000008c62f002308ba2c0022d8ac00)))
    (selectWord 9 (fun _ ↦ 0xb26c7002c8b1ac4002c5b0c00002c2b0000b06bf00000afabc002bdaeeb9002baae000002b7ad400adab4ac800aceb100000ac2ae002afab400002acaa800aaea9a9c00aa2a600000a96a3002a4a8800002a1a7c00a829ea7000a769b00000a6a9800299a5e9500296a500000293a4400a4a9000000a3e8d0028ea328a0028ba240000288a1800a1e85a0c00a128200000a067f002809f8000027d9ec009f27a)
    (selectWord 10 (fun _ ↦ 0x318c580000315c4c00c5312c4000c470f00000c3b0c0030dc2c000030ac2000c2707c1400c1b0400000c0f0100302c02fe002ffbf400002fcbe800beef900000be2f6002f7bd6f3002f4bc800002f1bbc00bc2ee00000bb6eb002ecbaae8002e9b9c00002e6b9000b96e3b8400b8ae000000b7edd002deb7000002dbb6400b6ad8b5800b5ed500000b52d2002d3b4400002d0b3800b3ecdb2c00b32ca00000)
    (fun _ ↦ 0xd2800d2f4900000d234600347d140000344d0800d0f41cfc00d033e00000cf73b0033cce80000339cdc00ce336cd000cd73300000ccb3000331cbf2d0032ecb0000032bca400cab2800000c9f2500326c932200323c840000320c7800c7f1d00000c731a0031bc6717)))))

private def digitWord (n : ℕ) : ℕ :=
  (digitWordWords (n/128) >>> (10*(n%128))) % 1024


private def checkDigit (n : ℕ) := digitWord n == scan low 4 11 n 1 0

private theorem digitCheckedB0 : Block checkDigit 0 512 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 0) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 32) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 64) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 96) (k := 32) (p := checkDigit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 128) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 160) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 192) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 224) (k := 32) (p := checkDigit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 256) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 288) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 320) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 352) (k := 32) (p := checkDigit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 384) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 416) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 448) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 480) (k := 32) (p := checkDigit) (by decide +kernel))))))

private theorem digitCheckedB16 : Block checkDigit 512 1024 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 512) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 544) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 576) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 608) (k := 32) (p := checkDigit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 640) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 672) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 704) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 736) (k := 32) (p := checkDigit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 768) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 800) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 832) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 864) (k := 32) (p := checkDigit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 896) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 928) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 960) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 992) (k := 32) (p := checkDigit) (by decide +kernel))))))

private theorem digitCheckedB32 : Block checkDigit 1024 1364 :=
  (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 1024) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 1056) (k := 32) (p := checkDigit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 1088) (k := 32) (p := checkDigit) (by decide +kernel))
    (joinBlocks (every_ok (a := 1120) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 1152) (k := 32) (p := checkDigit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (every_ok (a := 1184) (k := 32) (p := checkDigit) (by decide +kernel))
    (joinBlocks (every_ok (a := 1216) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 1248) (k := 32) (p := checkDigit) (by decide +kernel))))
    (joinBlocks (every_ok (a := 1280) (k := 32) (p := checkDigit) (by decide +kernel))
    (joinBlocks (every_ok (a := 1312) (k := 32) (p := checkDigit) (by decide +kernel))
    (every_ok (a := 1344) (k := 20) (p := checkDigit) (by decide +kernel))))))

private theorem digitChecked : ∀ n < 1364, checkDigit n = true :=
  coversZero (joinBlocks digitCheckedB0 (joinBlocks digitCheckedB16 digitCheckedB32))


private def Stage (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :=
  ∀ n a d, n < lucas k → f n a d = finish n a d

private def level15 (n a d : ℕ) : ℕ :=
  let v := digitWord n
  if v = 0 then d else a + (v-1)

private theorem level15_ok : Stage 15 level15 := by
  intro n a d hn
  have hv : digitWord n = scan low 4 11 n 1 0 := eq_of_beq (digitChecked n hn)
  rw [scan_ok (by decide) (fun _ _ _ hn ↦ low_ok hn _ _) _ _ _ _ hn] at hv
  unfold level15
  rw [hv]
  dsimp only
  unfold finish
  split_ifs <;> omega

private def extend (w u : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (n a d : ℕ) : ℕ :=
  if n < w then f n a d else f (n-w) (a+u) d

private theorem extend_ok {k : ℕ} (hk : 4 ≤ k) {f} (hf : Stage k f) :
    Stage (k+1) (extend (lucas k) (lucas (k-1)) f) := by
  intro n a d hn
  unfold extend
  split_ifs with hl
  · exact hf _ _ _ hl
  · rw [finish_strip a d hk (by omega) hn]
    apply hf
    have he : lucas (k+1) = lucas k + lucas (k-1) := by
      rw [show k+1 = (k-1)+2 by omega, lucas_rec, show k-1+1=k by omega]
    have hm := lucas_mono (show 1 ≤ k-1 by omega) (show k-1 ≤ k by omega)
    omega

 
private theorem nextWeight {k x y : ℕ} (hx : lucas k = x) (hy : lucas (k+1) = y) :
    lucas (k+2) = y+x := by rw [lucas_rec, hx, hy]

private theorem extendAt {k w u : ℕ} {f} (hk : 4 ≤ k) (hw : lucas k = w)
    (hu : lucas (k-1) = u) (hf : Stage k f) : Stage (k+1) (extend w u f) := by
  rw [← hw, ← hu]
  exact extend_ok hk hf

private theorem stage_step {k w : ℕ} {f} (hf : Stage k f) (hw : lucas k = w)
    {n : ℕ} (hn : n < w) : f n 0 (2*n) = step n := by
  rw [hf _ _ _ (hw ▸ hn)]
  rw [lucas_step_tail_rule]
  simp only [finish, Nat.zero_add]

private theorem wt0 : lucas 0 = 2 := rfl
private theorem wt1 : lucas 1 = 1 := rfl
private theorem wt2 : lucas 2 = 3 := nextWeight wt0 wt1
private theorem wt3 : lucas 3 = 4 := nextWeight wt1 wt2
private theorem wt4 : lucas 4 = 7 := nextWeight wt2 wt3
private theorem wt5 : lucas 5 = 11 := nextWeight wt3 wt4
private theorem wt6 : lucas 6 = 18 := nextWeight wt4 wt5
private theorem wt7 : lucas 7 = 29 := nextWeight wt5 wt6
private theorem wt8 : lucas 8 = 47 := nextWeight wt6 wt7
private theorem wt9 : lucas 9 = 76 := nextWeight wt7 wt8
private theorem wt10 : lucas 10 = 123 := nextWeight wt8 wt9
private theorem wt11 : lucas 11 = 199 := nextWeight wt9 wt10
private theorem wt12 : lucas 12 = 322 := nextWeight wt10 wt11
private theorem wt13 : lucas 13 = 521 := nextWeight wt11 wt12
private theorem wt14 : lucas 14 = 843 := nextWeight wt12 wt13
private theorem wt15 : lucas 15 = 1364 := nextWeight wt13 wt14
private theorem wt16 : lucas 16 = 2207 := nextWeight wt14 wt15
private theorem wt17 : lucas 17 = 3571 := nextWeight wt15 wt16
private theorem wt18 : lucas 18 = 5778 := nextWeight wt16 wt17
private theorem wt19 : lucas 19 = 9349 := nextWeight wt17 wt18
private theorem wt20 : lucas 20 = 15127 := nextWeight wt18 wt19
private theorem wt21 : lucas 21 = 24476 := nextWeight wt19 wt20
private theorem wt22 : lucas 22 = 39603 := nextWeight wt20 wt21
private theorem wt23 : lucas 23 = 64079 := nextWeight wt21 wt22
private theorem wt24 : lucas 24 = 103682 := nextWeight wt22 wt23
private theorem wt25 : lucas 25 = 167761 := nextWeight wt23 wt24
private theorem wt26 : lucas 26 = 271443 := nextWeight wt24 wt25
private theorem wt27 : lucas 27 = 439204 := nextWeight wt25 wt26
private theorem wt28 : lucas 28 = 710647 := nextWeight wt26 wt27
private theorem wt29 : lucas 29 = 1149851 := nextWeight wt27 wt28
private theorem wt30 : lucas 30 = 1860498 := nextWeight wt28 wt29
private theorem wt31 : lucas 31 = 3010349 := nextWeight wt29 wt30
private theorem wt32 : lucas 32 = 4870847 := nextWeight wt30 wt31
private theorem wt33 : lucas 33 = 7881196 := nextWeight wt31 wt32
private theorem wt34 : lucas 34 = 12752043 := nextWeight wt32 wt33
private theorem wt35 : lucas 35 = 20633239 := nextWeight wt33 wt34
private theorem wt36 : lucas 36 = 33385282 := nextWeight wt34 wt35
private theorem wt37 : lucas 37 = 54018521 := nextWeight wt35 wt36
private theorem wt38 : lucas 38 = 87403803 := nextWeight wt36 wt37
private theorem wt39 : lucas 39 = 141422324 := nextWeight wt37 wt38
private theorem wt40 : lucas 40 = 228826127 := nextWeight wt38 wt39
private theorem wt41 : lucas 41 = 370248451 := nextWeight wt39 wt40
private theorem wt42 : lucas 42 = 599074578 := nextWeight wt40 wt41
private theorem wt43 : lucas 43 = 969323029 := nextWeight wt41 wt42
private theorem wt44 : lucas 44 = 1568397607 := nextWeight wt42 wt43
private theorem wt45 : lucas 45 = 2537720636 := nextWeight wt43 wt44
private theorem wt46 : lucas 46 = 4106118243 := nextWeight wt44 wt45
private theorem wt47 : lucas 47 = 6643838879 := nextWeight wt45 wt46
private theorem wt48 : lucas 48 = 10749957122 := nextWeight wt46 wt47
private theorem wt49 : lucas 49 = 17393796001 := nextWeight wt47 wt48
private theorem wt50 : lucas 50 = 28143753123 := nextWeight wt48 wt49
private theorem wt51 : lucas 51 = 45537549124 := nextWeight wt49 wt50
private theorem wt52 : lucas 52 = 73681302247 := nextWeight wt50 wt51
private def level16 := extend 1364 843 level15
private theorem level16_ok : Stage 16 level16 := extendAt (by decide) wt15 wt14 level15_ok
private def level17 := extend 2207 1364 level16
private theorem level17_ok : Stage 17 level17 := extendAt (by decide) wt16 wt15 level16_ok
private def level18 := extend 3571 2207 level17
private theorem level18_ok : Stage 18 level18 := extendAt (by decide) wt17 wt16 level17_ok
private def level19 := extend 5778 3571 level18
private theorem level19_ok : Stage 19 level19 := extendAt (by decide) wt18 wt17 level18_ok
private def level20 := extend 9349 5778 level19
private theorem level20_ok : Stage 20 level20 := extendAt (by decide) wt19 wt18 level19_ok
private def level21 := extend 15127 9349 level20
private theorem level21_ok : Stage 21 level21 := extendAt (by decide) wt20 wt19 level20_ok
private def level22 := extend 24476 15127 level21
private theorem level22_ok : Stage 22 level22 := extendAt (by decide) wt21 wt20 level21_ok
private def level23 := extend 39603 24476 level22
private theorem level23_ok : Stage 23 level23 := extendAt (by decide) wt22 wt21 level22_ok
private def level24 := extend 64079 39603 level23
private theorem level24_ok : Stage 24 level24 := extendAt (by decide) wt23 wt22 level23_ok
private def level25 := extend 103682 64079 level24
private theorem level25_ok : Stage 25 level25 := extendAt (by decide) wt24 wt23 level24_ok
private def level26 := extend 167761 103682 level25
private theorem level26_ok : Stage 26 level26 := extendAt (by decide) wt25 wt24 level25_ok
private def level27 := extend 271443 167761 level26
private theorem level27_ok : Stage 27 level27 := extendAt (by decide) wt26 wt25 level26_ok
private def level28 := extend 439204 271443 level27
private theorem level28_ok : Stage 28 level28 := extendAt (by decide) wt27 wt26 level27_ok
private def level29 := extend 710647 439204 level28
private theorem level29_ok : Stage 29 level29 := extendAt (by decide) wt28 wt27 level28_ok
private def level30 := extend 1149851 710647 level29
private theorem level30_ok : Stage 30 level30 := extendAt (by decide) wt29 wt28 level29_ok
private def level31 := extend 1860498 1149851 level30
private theorem level31_ok : Stage 31 level31 := extendAt (by decide) wt30 wt29 level30_ok
private def level32 := extend 3010349 1860498 level31
private theorem level32_ok : Stage 32 level32 := extendAt (by decide) wt31 wt30 level31_ok
private def level33 := extend 4870847 3010349 level32
private theorem level33_ok : Stage 33 level33 := extendAt (by decide) wt32 wt31 level32_ok
private def level34 := extend 7881196 4870847 level33
private theorem level34_ok : Stage 34 level34 := extendAt (by decide) wt33 wt32 level33_ok
private def level35 := extend 12752043 7881196 level34
private theorem level35_ok : Stage 35 level35 := extendAt (by decide) wt34 wt33 level34_ok
private def level36 := extend 20633239 12752043 level35
private theorem level36_ok : Stage 36 level36 := extendAt (by decide) wt35 wt34 level35_ok
private def level37 := extend 33385282 20633239 level36
private theorem level37_ok : Stage 37 level37 := extendAt (by decide) wt36 wt35 level36_ok
private def level38 := extend 54018521 33385282 level37
private theorem level38_ok : Stage 38 level38 := extendAt (by decide) wt37 wt36 level37_ok
private def level39 := extend 87403803 54018521 level38
private theorem level39_ok : Stage 39 level39 := extendAt (by decide) wt38 wt37 level38_ok
private def level40 := extend 141422324 87403803 level39
private theorem level40_ok : Stage 40 level40 := extendAt (by decide) wt39 wt38 level39_ok
private def level41 := extend 228826127 141422324 level40
private theorem level41_ok : Stage 41 level41 := extendAt (by decide) wt40 wt39 level40_ok
private def level42 := extend 370248451 228826127 level41
private theorem level42_ok : Stage 42 level42 := extendAt (by decide) wt41 wt40 level41_ok
private def level43 := extend 599074578 370248451 level42
private theorem level43_ok : Stage 43 level43 := extendAt (by decide) wt42 wt41 level42_ok
private def level44 := extend 969323029 599074578 level43
private theorem level44_ok : Stage 44 level44 := extendAt (by decide) wt43 wt42 level43_ok
private def level45 := extend 1568397607 969323029 level44
private theorem level45_ok : Stage 45 level45 := extendAt (by decide) wt44 wt43 level44_ok
private def level46 := extend 2537720636 1568397607 level45
private theorem level46_ok : Stage 46 level46 := extendAt (by decide) wt45 wt44 level45_ok
private def level47 := extend 4106118243 2537720636 level46
private theorem level47_ok : Stage 47 level47 := extendAt (by decide) wt46 wt45 level46_ok
private def level48 := extend 6643838879 4106118243 level47
private theorem level48_ok : Stage 48 level48 := extendAt (by decide) wt47 wt46 level47_ok
private def level49 := extend 10749957122 6643838879 level48
private theorem level49_ok : Stage 49 level49 := extendAt (by decide) wt48 wt47 level48_ok
private def level50 := extend 17393796001 10749957122 level49
private theorem level50_ok : Stage 50 level50 := extendAt (by decide) wt49 wt48 level49_ok
private def level51 := extend 28143753123 17393796001 level50
private theorem level51_ok : Stage 51 level51 := extendAt (by decide) wt50 wt49 level50_ok
private def level52 := extend 45537549124 28143753123 level51
private theorem level52_ok : Stage 52 level52 := extendAt (by decide) wt51 wt50 level51_ok

private def fast (n : ℕ) : ℕ :=
  if n < 1364 then level15 n 0 (2*n) else
  if n < 24476 then level21 n 0 (2*n) else
  if n < 167761 then level25 n 0 (2*n) else
  if n < 4870847 then level32 n 0 (2*n) else
  if n < 228826127 then level40 n 0 (2*n) else
  if n < 73681302247 then level52 n 0 (2*n) else
  step n

private theorem fast_eq (n : ℕ) : fast n = step n := by
  unfold fast
  split_ifs with h h h h h h
  · exact stage_step level15_ok wt15 h
  · exact stage_step level21_ok wt21 h
  · exact stage_step level25_ok wt25 h
  · exact stage_step level32_ok wt32 h
  · exact stage_step level40_ok wt40 h
  · exact stage_step level52_ok wt52 h
  · rfl
private def durationWords : ℕ → ℕ :=
  (selectWord 78 (selectWord 39 (selectWord 19 (selectWord 9 (selectWord 4 (selectWord 2 (selectWord 1 (fun _ ↦ 0x480100403004010940300401028010040100c010046e00c0100403004010040300401014050040100c010040800c01004710040100403004010140f0040100c010040100c0100473000010040300401064030040100c010040100c01004050140100403004011f40300401020010040100c010040100c0100403004010040300401014000040100c010040800c010040a004010040300401018000040100001)
    (fun _ ↦ 0x40300401014050040100c010040a00c010040800401004030040108c030040100c010040100c0100405130010040300401020030040111c010040100c010040502801004030040100403004010280d0040100c010041b00c0100403004010040300401014050040100c010041b00c01004080040100403004010140f0040100c010040100c01004051440100403004011e003004010b0010040100c0100405))
    (selectWord 3 (fun _ ↦ 0x40100c010040100c01004050140100403004010340300401020010040100c010043600c0100403004010040300401014730040100c010040800c010040a004010040300401014190040100c010041400c010040d0040100403004010b0030040100c010040100c010040501401004030040102003004010e4010040100c01004051d801004030040100403004010340a0040100c010044500c010041600401)
    (fun _ ↦ 0xc010042300c0100403004010040300401014050040100c010040f00c01004080040100403004010145b0040100c010040100c01004050280100403004010580300401058010040100c01004050140100403004010bc03004010a0010040100c010041600c0100403004010040300401014140040100c010040800c01004250040100403004010140f0040100c010040100c010040a03c01004030040102803)))
    (selectWord 6 (selectWord 5 (fun _ ↦ 0x416004010040300401094030040100c010040100c010040501401004030040102003004010a8010040100c0100405080010040300401004030040103c580040100c010041e00c0100403004010040300401014050040100c010041400c010040800401004030040103c030040100c010040100c0100405048010040300401020030040114c010040100c0100405108010040300401004030040106c1b00401)
    (fun _ ↦ 0x4010280300401020010040100c010042800c01004030040100403004010141b0040100c010040800c010040d0040100403004010140a0040100c010040100c010040a0b0010040300401028030040100c010040100c01004050140100403004011b80300401020010040100c010042a00c0100403004010040300401014230040100c010041600c010040a0040100403004010143b0040100c010043b00c01))
    (selectWord 7 (fun _ ↦ 0x14050040100c010041400c01004080040100403004010e4030040100c010040100c01004050480100403004010200300401028010040100c010040503401004030040103c030040103c010040100c010040d00c0100403004010040300401014050040100c010040800c0100408004010040300401014360040100c010040100c010041402801004030040103403004011e0010040100c01004050140100403)
    (selectWord 8 (fun _ ↦ 0x40100c01004050140100403004010280300401020010040100c01004052880100403004010040300401014310040100c010043600c010040f004010040300401014050040100c010047600c010041b00401004030040106c030040100c010040100c01004050140100403004010200300401050010040100c010040505001004030040100403004012d4250040100c010040a00c0100403004010040300401)
    (fun _ ↦ 0xc0100403004010040300401014050040100c010040800c01004b3004010040300401014140040100c010040100c010040f028010040300401130030040100c010040100c01004050140100403004010280300401020010040100c010040d00c01004030040100403004010140d0040100c010040800c01004690040100403004010140a0040100c010040100c010040a078010040300401050030040100c01)))))
    (selectWord 14 (selectWord 11 (selectWord 10 (fun _ ↦ 0x40300401094030040100c010040100c0100405080010040300401020030040103c010040100c01004050d801004030040100403004010289a0040100c010040a00c0100403004010040300401014050040100c010040d00c010040800401004030040103c030040100c010040100c01004051940100403004010ec0300401028010040100c010040506c0100403004010340300401050010040100c0100412)
    (fun _ ↦ 0x401020010040100c01004b000c0100403004010040300401014120040100c010040800c010040a004010040300401014280040100c010040100c010040f0a0010040300401058030040100c010040100c01004050140100403004010580300401020010040100c0100405050010040300401004030040116c0a0040100c010046700c010040d004010040300401014050040100c010040a00c010040800401))
    (selectWord 12 (fun _ ↦ 0xc010042c00c0100408004010040300401014120040100c010040100c01004050340100403004011440300401058010040100c01004051300100403004010500300401028010040100c010046c00c0100403004010040300401014050040100c010040800c010042f004010040300401014190040100c010040100c0100412058010040300401094030040100c010040100c01004050140100403004010e403)
    (selectWord 13 (fun _ ↦ 0x405014010040300401020030040106c010040100c01004051b001004030040100403004011000a0040100c010040d00c0100458004010040300401014050040100c010040a00c0100408004010040300401058030040100c010040100c01004054f80100403004010200300401058010040100c010040502801004030040100403004010280f0040100c010040a00c01004030040100403004010140500401)
    (fun _ ↦ 0x4010040300401014050040100c010040800c010040f0040100403004010140d0040100c010040100c010040a0b0010040300401028030040100c010040100c010040501401004030040103c0300401020010040100c010048e00c01004030040100403004010142f0040100c010040800c010040a0040100403004010141b0040100c010041200c010040d0040100403004010b0030040100c010040100c01))))
    (selectWord 16 (selectWord 15 (fun _ ↦ 0x48030040100c010040100c010040503401004030040102003004010a0010040100c01004050a8010040300401004030040103c0f0040100c010042f00c0100403004010040300401014050040100c010041400c01004080040100403004010141b0040100c010040100c01004050280100403004010800300401048010040100c010040501401004030040105803004010d0010040100c010042c00c0100403)
    (fun _ ↦ 0x40100c010041900c0100403004010040300401014690040100c010046900c010040a004010040300401014160040100c010045300c010040f004010040300401100030040100c010040100c0100405014010040300401020030040103c010040100c01004050480100403004010040300401048400040100c010041400c0100403004010040300401014050040100c010040a00c0100408004010040300401))
    (selectWord 17 (fun _ ↦ 0xc01004080040100403004010140d0040100c010040100c010043102801004030040103c0300401108010040100c01004050140100403004010280300401020010040100c010043600c01004030040100403004010142c0040100c010040800c010040d0040100403004010140a0040100c010040100c010040a108010040300401028030040100c010040100c010040501401004030040106c030040102001)
    (selectWord 18 (fun _ ↦ 0x4030040102003004010d0010040100c01004050580100403004010040300401094190040100c010040a00c0100403004010040300401014050040100c010040f00c010040800401004030040108c030040100c010040100c01004050500100403004010200300401028010040100c010040511c0100403004010480300401268010040100c010040d00c0100403004010040300401014050040100c0100408)
    (fun _ ↦ 0x4010140f0040100c010040800c010040f0040100403004010140a0040100c010040100c010040a034010040300401158030040100c010040100c01004050140100403004010280300401020010040100c01004050d801004030040100403004010142c0040100c010042500c010041e0040100403004010141b0040100c010041e00c010040a004010040300401050030040100c010040100c010040501401))))))
    (selectWord 29 (selectWord 24 (selectWord 21 (selectWord 20 (fun _ ↦ 0xc010040100c01004050800100403004011080300401028010040100c010040503c01004030040103c0300401064010040100c010041900c0100403004010040300401014050040100c010040800c0100414004010040300401014140040100c010040100c010040d0280100403004010640300401144010040100c01004050140100403004010280300401020010040100c010040d00c01004030040100403)
    (fun _ ↦ 0x40518001004030040100403004010140a0040100c010040f00c010042f004010040300401014050040100c010040a00c0100408004010040300401058030040100c010040100c01004051080100403004010200300401050010040100c01004051940100403004010040300401028160040100c010040a00c0100403004010040300401014050040100c010040d00c01004080040100403004010500300401))
    (selectWord 22 (fun _ ↦ 0x4010040300401014120040100c010040100c01004192b8010040300401058030040100c010040100c010040501401004030040103c0300401020010040100c010041200c01004030040100403004010140f0040100c010040800c010041e004010040300401014450040100c010040100c01004980c4010040300401058030040100c010040100c01004050140100403004010580300401020010040100c01)
    (selectWord 23 (fun _ ↦ 0x20030040108c010040100c01004050280100403004010040300401028340040100c010040a00c0100403004010040300401014050040100c010040f00c0100408004010040300401014160040100c010040100c010040503401004030040103c0300401028010040100c010040503c01004030040106c03004010bc010040100c010043100c0100403004010040300401014050040100c010040800c0100423)
    (fun _ ↦ 0x40100c010040800c010040a0040100403004010140d0040100c010044f00c010045d0040100403004010d8030040100c010040100c01004050140100403004010200300401020010040100c01004050b0010040300401004030040108c0a0040100c010040d00c0100412004010040300401014050040100c010040a00c0100408004010040300401050030040100c010040100c01004051a4010040300401))))
    (selectWord 26 (selectWord 25 (fun _ ↦ 0xc01004050280100403004011440300401050010040100c01004050140100403004014ec03004011e0010040100c010042500c0100403004010040300401014050040100c010040800c01004160040100403004010140d0040100c010040100c0100416158010040300401028030040100c010040100c01004050140100403004010800300401020010040100c010041200c01004030040100403004010140f)
    (fun _ ↦ 0x4030040100403004010785d0040100c010040f00c0100403004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c01004050340100403004010200300401158010040100c01004050280100403004010040300401058120040100c010041200c0100403004010040300401014050040100c010040a00c01004080040100403004010141b0040100c0100401))
    (selectWord 27 (fun _ ↦ 0x4010144c0040100c010040100c010040a224010040300401028030040100c010040100c01004050140100403004010b00300401020010040100c010041600c01004030040100403004010140f0040100c010041600c010040a004010040300401014420040100c010040d00c0100495004010040300401144030040100c010040100c01004050140100403004010200300401048010040100c010040506401)
    (selectWord 28 (fun _ ↦ 0x28010040100c010040503c01004030040100403004010bc140040100c010040f00c0100403004010040300401014050040100c010040800c01004080040100403004010140d0040100c010040100c01004160280100403004010a80300401034010040100c01004050140100403004010280300401020010040100c010042000c01004030040100403004010140f0040100c010040800c01004160040100403)
    (fun _ ↦ 0x41400c0100420004010040300401014530040100c010040f00c010040a004010040300401100030040100c010040100c01004050140100403004010200300401048010040100c0100405078010040300401004030040108c200040100c010042000c0100403004010040300401014050040100c010042000c01004080040100403004010ec030040100c010040100c01004050a00100403004010200300401)))))
    (selectWord 34 (selectWord 31 (selectWord 30 (fun _ ↦ 0x2801004030040108c030040103c010040100c01004050140100403004010280300401020010040100c010040f00c01004030040100403004010147b0040100c010040800c01004400040100403004010140a0040100c010040100c010040a034010040300401028030040100c010040100c01004050140100403004010500300401020010040100c010040503c01004030040100403004010142a0040100c01)
    (fun _ ↦ 0x40300401028190040100c010040a00c0100403004010040300401014050040100c010041200c0100408004010040300401174030040100c010040100c01004050c40100403004010200300401028010040100c01004050480100403004010800300401034010040100c010041400c0100403004010040300401014050040100c010040800c01004140040100403004010141e0040100c010040100c010040d))
    (selectWord 32 (fun _ ↦ 0x40100c010040100c010041404801004030040103c030040100c010040100c01004050140100403004010640300401020010040100c010040519c01004030040100403004010140a0040100c010045300c0100436004010040300401014050040100c010042f00c0100414004010040300401398030040100c010040100c0100405094010040300401020030040148c010040100c0100405034010040300401)
    (selectWord 33 (fun _ ↦ 0xc010040505801004030040106c0300401048010040100c010058700c0100403004010040300401014050040100c010040800c010042a004010040300401014400040100c010040100c01004930bc010040300401080030040100c010040100c01004050140100403004010580300401020010040100c010040f00c01004030040100403004010140f0040100c010040800c010041b0040100403004010141b)
    (fun _ ↦ 0x414004010040300401014050040100c010040a00c010040800401004030040103c030040100c010040100c01004050a80100403004010200300401034010040100c01004050280100403004010040300401028200040100c010040a00c0100403004010040300401014050040100c010041600c010040800401004030040111c030040100c010040100c01004050c401004030040104803004010280100401))))
    (selectWord 36 (selectWord 35 (fun _ ↦ 0x401028030040100c010040100c01004050140100403004010480300401020010040100c010043900c01004030040100403004010143b0040100c010040800c010040a0040100403004010140d0040100c010042000c010042c004010040300401034030040100c010040100c01004050140100403004010200300401020010040100c010040506c010040300401004030040106c0a0040100c010041600c01)
    (fun _ ↦ 0x280d0040100c010043100c0100403004010040300401014050040100c010040a00c0100408004010040300401014510040100c010040100c010040503c01004030040105803004011f4010040100c01004050140100403004010800300401028010040100c010040f00c0100403004010040300401014050040100c010040800c01004160040100403004010141e0040100c010040100c01004120800100403))
    (selectWord 37 (fun _ ↦ 0x40d00c010041b00401004030040103c030040100c010040100c010040501401004030040102003004013a0010040100c010040506c01004030040100403004010340a0040100c010042000c010042a004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c0100405048010040300401020030040106c010040100c01004050280100403004010040300401)
    (selectWord 38 (fun _ ↦ 0x140100403004010280300401020010040100c010052d00c0100403004010040300401014140040100c010040800c01004c60040100403004010140f0040100c010040100c010040a080010040300401028030040100c010040100c01004050140100403004010340300401020010040100c010040f00c01004030040100403004010141b0040100c010041200c010040a004010040300401014120040100c01)
    (fun _ ↦ 0x40300401014050040100c010043400c0100408004010040300401080030040100c010040100c010040508c0100403004010200300401028010040100c01004050580100403004010040300401160140040100c010043b00c0100403004010040300401014050040100c010041200c0100408004010040300401014250040100c010040100c010044f0280100403004010500300401034010040100c0100405)))))))
    (selectWord 58 (selectWord 48 (selectWord 43 (selectWord 41 (selectWord 40 (fun _ ↦ 0x40100c010040100c01004050140100403004010640300401020010040100c010040509401004030040100403004010140d0040100c010041900c0100425004010040300401014190040100c010042f00c010040a004010040300401188030040100c010040100c01004050140100403004010200300401064010040100c01004050580100403004010040300401050650040100c010048400c010040300401)
    (fun _ ↦ 0xc010041600c0100403004010040300401014050040100c010040800c01004280040100403004010140f0040100c010040100c010040f02801004030040103403004012a4010040100c01004050140100403004010280300401020010040100c010042800c01004030040100403004010143e0040100c010040800c01004900040100403004010140a0040100c010040100c010040a03c01004030040102803))
    (selectWord 42 (fun _ ↦ 0x41400401004030040111c030040100c010040100c0100405014010040300401020030040103c010040100c01004050340100403004010040300401028190040100c010040a00c0100403004010040300401014050040100c010041200c01004080040100403004010b0030040100c010040100c01004050500100403004010200300401028010040100c010040503401004030040105003004010340100401)
    (fun _ ↦ 0x4010280300401020010040100c010042800c01004030040100403004010140d0040100c010040800c010042c0040100403004010140a0040100c010040100c010042a03c0100403004010b0030040100c010040100c01004050140100403004010280300401020010040100c01004050ec01004030040100403004010140a0040100c010042800c0100416004010040300401014050040100c010041200c01)))
    (selectWord 45 (selectWord 44 (fun _ ↦ 0x14050040100c010047800c0100408004010040300401048030040100c010040100c010040511c0100403004012540300401028010040100c01004050500100403004010340300401194010040100c010041400c0100403004010040300401014050040100c010040800c010040f0040100403004010140f0040100c010040100c010041603c010040300401048030040100c010040100c01004050140100403)
    (fun _ ↦ 0x40100c01004050140100403004010200300401020010040100c0100405034010040300401004030040103c0a0040100c010041900c010040d004010040300401014050040100c010040a00c01004080040100403004010bc030040100c010040100c01004050480100403004010200300401034010040100c010040502801004030040100403004010284f0040100c010040a00c0100403004010040300401))
    (selectWord 46 (fun _ ↦ 0xc0100403004010040300401014050040100c010040800c01004200040100403004010140f0040100c010040100c01004161580100403004010bc030040100c010040100c01004050140100403004010e40300401020010040100c01004cd00c0100403004010040300401014160040100c010040800c010040a004010040300401014120040100c010041600c0100414004010040300401034030040100c01)
    (selectWord 47 (fun _ ↦ 0x40300401048030040100c010040100c0100405048010040300401020030040106c010040100c010040502801004030040100403004010280d0040100c01004c400c0100403004010040300401014050040100c010040a00c0100408004010040300401014140040100c010040100c010040504801004030040105803004010e4010040100c01004050bc0100403004011940300401028010040100c010048e)
    (fun _ ↦ 0x401020010040100c010042a00c01004030040100403004010147f0040100c010040800c010040a0040100403004010140f0040100c010040f00c0100456004010040300401058030040100c010040100c01004050140100403004010200300401080010040100c010040508001004030040100403004010340a0040100c010044700c0100420004010040300401014050040100c010040a00c010040800401)))))
    (selectWord 53 (selectWord 50 (selectWord 49 (fun _ ↦ 0xc010042300c0100408004010040300401014160040100c010040100c0100405028010040300401114030040103c010040100c01004050140100403004010280300401020010040100c010041600c0100403004010040300401014140040100c010040800c0100412004010040300401014450040100c010040100c010040a03c010040300401028030040100c010040100c010040501401004030040103403)
    (fun _ ↦ 0x4050140100403004010200300401080010040100c0100405130010040300401004030040103c310040100c010046200c0100403004010040300401014050040100c010044500c010040800401004030040106c030040100c010040100c010040505001004030040102003004015b0010040100c01004050a00100403004010040300401048230040100c010041b00c01004030040100403004010140500401))
    (selectWord 51 (fun _ ↦ 0x4010040300401014120040100c010040800c010040f0040100403004010140a0040100c010040100c010040a928010040300401028030040100c010040100c01004050140100403004010580300401020010040100c010042500c01004030040100403004010140d0040100c010040f00c010040a0040100403004010140f0040100c01004a600c0100478004010040300401058030040100c010040100c01)
    (selectWord 52 (fun _ ↦ 0x50030040100c010040100c01004050580100403004010200300401028010040100c010040503401004030040103c030040103c010040100c010040d00c0100403004010040300401014050040100c010040800c0100408004010040300401014120040100c010040100c01004390280100403004010340300401058010040100c01004050140100403004010280300401020010040100c010041200c0100403)
    (fun _ ↦ 0x40100c01004050500100403004010040300401014120040100c010042a00c010040f004010040300401014050040100c010041600c0100428004010040300401050030040100c010040100c01004050140100403004010200300401064010040100c01004050e40100403004010040300401108390040100c010040a00c0100403004010040300401014050040100c010041400c0100408004010040300401))))
    (selectWord 55 (selectWord 54 (fun _ ↦ 0xc0100416004010040300401014120040100c010040100c0100462094010040300401210030040100c010040100c01004050140100403004010280300401020010040100c010040d00c01004030040100403004010140d0040100c010040800c01004140040100403004010140a0040100c010040100c010040a03c010040300401050030040100c010040100c0100405014010040300401028030040102001)
    (fun _ ↦ 0x403004010200300401078010040100c01004050580100403004010040300401028160040100c010040a00c0100403004010040300401014050040100c010040d00c0100408004010040300401050030040100c010040100c01004050780100403004010bc0300401028010040100c01004050580100403004010340300401050010040100c010041b00c0100403004010040300401014050040100c0100408))
    (selectWord 56 (fun _ ↦ 0x401014190040100c010040800c010040a0040100403004010140f0040100c010040100c010040f05801004030040103c030040100c010040100c01004050140100403004010200300401020010040100c0100405034010040300401004030040127c0a0040100c010041200c010040d004010040300401014050040100c010040a00c010040800401004030040106c030040100c010040100c010040506c01)
    (selectWord 57 (fun _ ↦ 0xc010040100c0100405034010040300401048030040103c010040100c010040506c01004030040103c0300401028010040100c010041e00c0100403004010040300401014050040100c010040800c0100414004010040300401014160040100c010040100c010043e0e40100403004010d0030040100c010040100c010040501401004030040108c0300401020010040100c010048900c01004030040100403)
    (fun _ ↦ 0x405048010040300401004030040106c0a0040100c010041900c010040f004010040300401014050040100c010040a00c0100408004010040300401048030040100c010040100c01004050bc0100403004010200300401048010040100c01004050280100403004010040300401028120040100c010040a00c0100403004010040300401014050040100c010043600c01004080040100403004010142c00401))))))
    (selectWord 68 (selectWord 63 (selectWord 60 (selectWord 59 (fun _ ↦ 0x40100403004010140d0040100c010040100c010040a050010040300401028030040100c010040100c010040501401004030040103c0300401020010040100c010041e00c01004030040100403004010141e0040100c010040800c010040a0040100403004010140f0040100c010041e00c010040d004010040300401058030040100c010040100c01004050140100403004010200300401078010040100c01)
    (fun _ ↦ 0x200300401240010040100c01004050800100403004010040300401079320040100c010040f00c0100403004010040300401014050040100c010041400c01004080040100403004010142c0040100c010040100c01004050280100403004010480300401194010040100c01004050140100403004011e00300401058010040100c010043600c0100403004010040300401014400040100c010040800c0100414))
    (selectWord 61 (fun _ ↦ 0x40100c010056a00c010040a004010040300401014250040100c010047b00c010040f004010040300401058030040100c010040100c01004050140100403004010200300401048010040100c01004053980100403004010040300401108140040100c010042a00c0100403004010040300401014050040100c010040a00c0100408004010040300401058030040100c010040100c0100405034010040300401)
    (selectWord 62 (fun _ ↦ 0xc010047302801004030040103c0300401078010040100c01004050140100403004010280300401020010040100c010041e00c01004030040100403004010144a0040100c010040800c010040d0040100403004010140a0040100c010040100c010040a16c010040300401028030040100c010040100c01004050140100403004010b00300401020010040100c010043100c010040300401004030040101414)
    (fun _ ↦ 0x40300401004030040106c560040100c010040a00c0100403004010040300401014050040100c010040f00c01004080040100403004010ec030040100c010040100c010040538c0100403004010200300401028010040100c01004050500100403004010780300401058010040100c010040d00c0100403004010040300401014050040100c010040800c01004080040100403004010140d0040100c0100401))))
    (selectWord 65 (selectWord 64 (fun _ ↦ 0x4010140a0040100c010040100c010040a03401004030040103c030040100c010040100c01004050140100403004010280300401020010040100c010040516c01004030040100403004010140f0040100c01004b500c0100436004010040300401014050040100c010041400c010040a00401004030040103c030040100c010040100c0100405014010040300401020030040108c010040100c01004050ec01)
    (fun _ ↦ 0x28010040100c010040506c0100403004010480300401130010040100c010040f00c0100403004010040300401014050040100c010040800c0100440004010040300401014250040100c010040100c010040d028010040300401050030040106c010040100c01004050140100403004010280300401020010040100c010040d00c01004030040100403004010140f0040100c010040800c010040f0040100403))
    (selectWord 66 (fun _ ↦ 0x40f00c0100412004010040300401014050040100c010040a00c0100408004010040300401304030040100c010040100c010040506c0100403004010200300401050010040100c01004050f80100403004010040300401028120040100c010040a00c0100403004010040300401014050040100c010040d00c01004080040100403004011c4030040100c010040100c01004050640100403004010b00300401)
    (selectWord 67 (fun _ ↦ 0x114010040300401078030040100c010040100c010040501401004030040103c0300401020010040100c010041400c01004030040100403004010140f0040100c010040800c01004600040100403004010142a0040100c010040100c010043e0d80100403004012c0030040100c010040100c01004050140100403004010bc0300401020010040100c010040503c01004030040100403004010140a0040100c01)
    (fun _ ↦ 0x40300401028120040100c010040a00c0100403004010040300401014050040100c010040f00c01004080040100403004010141b0040100c010040100c01004050340100403004010500300401188010040100c01004050500100403004010780300401050010040100c010043900c0100403004010040300401014050040100c010040800c010041e004010040300401014140040100c010040100c0100412)))))
    (selectWord 73 (selectWord 70 (selectWord 69 (fun _ ↦ 0x40100c010041200c010040d00401004030040103c030040100c010040100c01004050140100403004010200300401020010040100c010040503c01004030040100403004010800a0040100c010040d00c010049d004010040300401014050040100c010040a00c0100408004010040300401050030040100c010040100c010040508c0100403004010200300401078010040100c0100405028010040300401)
    (fun _ ↦ 0xc0100405014010040300401064030040103c010040100c010041200c0100403004010040300401014050040100c010040800c010043b0040100403004010140d0040100c010040100c010042a0c4010040300401028030040100c010040100c01004050140100403004010d80300401020010040100c010042a00c01004030040100403004010140f0040100c010040800c010040a0040100403004010140d))
    (selectWord 71 (fun _ ↦ 0x403004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c01004050340100403004010200300401058010040100c010040502801004030040100403004010582a0040100c010046000c0100403004010040300401014050040100c010040a00c0100408004010040300401014160040100c010040100c010040502801004030040107803004010d80100401)
    (selectWord 72 (fun _ ↦ 0x401028030040100c010040100c01004050140100403004010c40300401020010040100c010041b00c01004030040100403004010140f0040100c010041b00c010040a0040100403004010143b0040100c010040d00c0100416004010040300401048030040100c010040100c01004050140100403004010200300401144010040100c010040503c01004030040100403004010b0140040100c010040f00c01)
    (fun _ ↦ 0x11c310040100c010041200c0100403004010040300401014050040100c010040800c01004080040100403004010140d0040100c010040100c010042802801004030040111c0300401034010040100c01004050140100403004010280300401020010040100c010042000c01004030040100403004010140f0040100c010040800c010040d0040100403004010140a0040100c010040100c010040a0480100403))))
    (selectWord 75 (selectWord 74 (fun _ ↦ 0x41400c010040a0040100403004010e4030040100c010040100c01004050140100403004010200300401058010040100c010040503c01004030040100403004010c42a0040100c010043400c0100403004010040300401014050040100c010046200c01004080040100403004010b0030040100c010040100c01004051580100403004010200300401028010040100c010040506c0100403004010040300401)
    (fun _ ↦ 0x140100403004010280300401020010040100c010040f00c0100403004010040300401014e30040100c010040800c01004400040100403004010140a0040100c010040100c010040a034010040300401028030040100c010040100c01004050140100403004010640300401020010040100c010040503c01004030040100403004010147b0040100c010048e00c01004310040100403004010141e0040100c01))
    (selectWord 76 (fun _ ↦ 0x40300401014050040100c010040d00c01004080040100403004010d8030040100c010040100c01004054a80100403004010200300401028010040100c01004050580100403004010480300401034010040100c010041400c0100403004010040300401014050040100c010040800c0100465004010040300401014200040100c010040100c010040d0280100403004010780300401048010040100c0100405)
    (selectWord 77 (fun _ ↦ 0x40100c010040100c010040501401004030040103c0300401020010040100c01004050d001004030040100403004010140a0040100c01004a200c0100471004010040300401014050040100c010041b00c0100436004010040300401094030040100c010040100c01004050940100403004010200300401114010040100c010040503c01004030040100403004010282f0040100c010040a00c010040300401)
    (fun _ ↦ 0xc010042000c0100403004010040300401014050040100c010040800c0100419004010040300401014160040100c010040100c01004ae06c0100403004010d8030040100c010040100c010040501401004030040106c0300401020010040100c010040f00c0100403004010040300401014280040100c010040800c0100412004010040300401014120040100c010040100c010041409401004030040104803))))))))
    (selectWord 117 (selectWord 97 (selectWord 87 (selectWord 82 (selectWord 80 (selectWord 79 (fun _ ↦ 0x40800401004030040103c030040100c010040100c01004051800100403004010200300401034010040100c01004050280100403004010040300401028580040100c010040a00c0100403004010040300401014050040100c010043400c0100408004010040300401080030040100c010040100c01004050580100403004011880300401028010040100c01004051fc0100403004010e403004010c40100401)
    (fun _ ↦ 0x4010800300401020010040100c010043e00c0100403004010040300401014230040100c010040800c010040a0040100403004010140d0040100c010041900c010040f004010040300401034030040100c010040100c01004050140100403004010200300401020010040100c010040505801004030040100403004010480a0040100c010040d00c0100431004010040300401014050040100c010040a00c01))
    (selectWord 81 (fun _ ↦ 0x14050040100c010040a00c0100408004010040300401014310040100c010040100c01004050940100403004010580300401050010040100c01004050140100403004010ec0300401064010040100c010040f00c0100403004010040300401014050040100c010040800c0100420004010040300401014190040100c010040100c010044a080010040300401028030040100c010040100c01004050140100403)
    (fun _ ↦ 0x40100c01004050140100403004010200300401058010040100c01004050a801004030040100403004010580a0040100c010042500c0100403004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c010040505801004030040102003004010b0010040100c010040502801004030040100403004010280d0040100c010041200c0100403004010040300401)))
    (selectWord 84 (selectWord 83 (fun _ ↦ 0xc0100403004010040300401014120040100c010040800c010040f0040100403004010140f0040100c010040100c010040a094010040300401028030040100c010040100c01004050140100403004010340300401020010040100c010040f00c0100403004010040300401014140040100c010041600c010040a004010040300401014280040100c010040d00c01004360040100403004011cc030040100c01)
    (fun _ ↦ 0x403004012ac030040100c010040100c010040506c0100403004010200300401028010040100c01004050e4010040300401004030040103c190040100c010041200c0100403004010040300401014050040100c010046000c0100408004010040300401014120040100c010040100c01004120280100403004010580300401034010040100c01004050140100403004010280300401020010040100c010041b))
    (selectWord 85 (fun _ ↦ 0x401020010040100c010040514c01004030040100403004010140d0040100c010043600c010041e004010040300401014340040100c010049a00c010040a0040100403004010bc030040100c010040100c010040501401004030040102003004010d8010040100c01004050580100403004010040300401078140040100c010041b00c0100403004010040300401014050040100c010049a00c010040800401)
    (selectWord 86 (fun _ ↦ 0xc010040800c01004200040100403004010144c0040100c010040100c010040f02801004030040103403004012d4010040100c01004050140100403004010280300401020010040100c010041600c0100403004010040300401014230040100c010040800c010041b0040100403004010140a0040100c010040100c010040a03c010040300401028030040100c010040100c010040501401004030040105003)
    (fun _ ↦ 0x405014010040300401020030040103c010040100c01004050340100403004010040300401028140040100c010040a00c0100403004010040300401014050040100c010043400c0100408004010040300401298030040100c010040100c01004051b80100403004010200300401028010040100c01004050340100403004010500300401034010040100c010043900c01004030040100403004010140500401)))))
    (selectWord 92 (selectWord 89 (selectWord 88 (fun _ ↦ 0x40100403004010140d0040100c010040800c010042a0040100403004010140a0040100c010040100c010040f03c0100403004011e0030040100c010040100c01004050140100403004011140300401020010040100c010040508001004030040100403004010140a0040100c010041400c0100431004010040300401014050040100c010042000c01004140040100403004011e0030040100c010040100c01)
    (fun _ ↦ 0xa0030040100c010040100c010040506c0100403004013980300401028010040100c01004050a0010040300401034030040103c010040100c010042a00c0100403004010040300401014050040100c010040800c010040f004010040300401014360040100c010040100c010041403c0100403004010a8030040100c010040100c01004050140100403004010280300401020010040100c010044c00c0100403))
    (selectWord 90 (fun _ ↦ 0x40100c0100405034010040300401004030040103c0a0040100c010040f00c0100425004010040300401014050040100c010040a00c01004080040100403004010d8030040100c010040100c010040508c0100403004010200300401034010040100c010040502801004030040100403004010282c0040100c010040a00c0100403004010040300401014050040100c010041900c0100408004010040300401)
    (selectWord 91 (fun _ ↦ 0xc010042f004010040300401014310040100c010040100c01004201cc010040300401028030040100c010040100c010040501401004030040103c0300401020010040100c010047100c0100403004010040300401014230040100c010040800c010040a004010040300401014160040100c010041b00c0100431004010040300401034030040100c010040100c0100405014010040300401020030040102001)
    (fun _ ↦ 0x40300401020030040103c010040100c010040502801004030040100403004010280d0040100c010041200c0100403004010040300401014050040100c010040a00c01004080040100403004010141b0040100c010040100c010040506c0100403004011440300401050010040100c01004050b00100403004010580300401028010040100c010041400c0100403004010040300401014050040100c0100408))))
    (selectWord 94 (selectWord 93 (fun _ ↦ 0x4010141e0040100c010047600c010040a0040100403004010140f0040100c010040f00c010040f004010040300401100030040100c010040100c01004050140100403004010200300401290010040100c010040504801004030040100403004010340a0040100c010043e00c0100476004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c01004051f401)
    (fun _ ↦ 0xc010040100c010040502801004030040103c030040103c010040100c01004050140100403004010280300401020010040100c010041200c01004030040100403004010144c0040100c010040800c0100425004010040300401014140040100c010040100c010040a03c010040300401028030040100c010040100c01004050140100403004010340300401020010040100c010045d00c01004030040100403))
    (selectWord 95 (fun _ ↦ 0x405080010040300401004030040103c2c0040100c010042300c0100403004010040300401014050040100c010046e00c010040800401004030040111c030040100c010040100c010040510801004030040102003004010c4010040100c010040511401004030040100403004010a0250040100c010044200c0100403004010040300401014050040100c01004a400c01004080040100403004010141200401)
    (selectWord 96 (fun _ ↦ 0x40100403004010140a0040100c010040100c010040a078010040300401028030040100c010040100c01004050140100403004011b80300401020010040100c010041600c01004030040100403004010140d0040100c010040f00c010040a0040100403004010140f0040100c010041900c0100412004010040300401058030040100c010040100c01004050140100403004010200300401080010040100c01)
    (fun _ ↦ 0x200300401028010040100c010040503401004030040103c0300401048010040100c010040d00c0100403004010040300401014050040100c010040800c01004080040100403004010147d0040100c010040100c010042f0280100403004010340300401058010040100c01004050140100403004010280300401020010040100c010041600c0100403004010040300401014140040100c010040800c01004ab))))))
    (selectWord 107 (selectWord 102 (selectWord 99 (selectWord 98 (fun _ ↦ 0x40100c010041600c010040f004010040300401014050040100c010042f00c0100414004010040300401058030040100c010040100c010040501401004030040102003004010bc010040100c010040503401004030040100403004010a8580040100c010040a00c0100403004010040300401014050040100c010042500c0100408004010040300401078030040100c010040100c0100405050010040300401)
    (fun _ ↦ 0xc010041606401004030040103c030040100c010040100c01004050140100403004010280300401020010040100c010040d00c01004030040100403004010140d0040100c010040800c01004230040100403004010140a0040100c010040100c010040a064010040300401078030040100c010040100c01004050140100403004010280300401020010040100c0100405058010040300401004030040101414))
    (selectWord 100 (fun _ ↦ 0x4030040100403004010282f0040100c010040a00c0100403004010040300401014050040100c010040f00c01004080040100403004013c0030040100c010040100c01004050d00100403004010a80300401028010040100c010040511c0100403004010340300401078010040100c010041e00c0100403004010040300401014050040100c010040800c0100447004010040300401014160040100c0100401)
    (selectWord 101 (fun _ ↦ 0x4010140f0040100c010040100c010041205801004030040103c030040100c010040100c01004050140100403004010200300401020010040100c010040503401004030040100403004010d80a0040100c010042a00c010040d004010040300401014050040100c010040a00c0100408004010040300401064030040100c010040100c010040503c0100403004010200300401230010040100c010040505801)
    (fun _ ↦ 0x3c010040100c01004051fc01004030040103c0300401028010040100c010046700c0100403004010040300401014050040100c010040800c0100414004010040300401014250040100c010040100c01004311cc010040300401914030040100c010040100c01004050140100403004010500300401020010040100c010041400c0100403004010040300401014280040100c010040800c010040a0040100403))))
    (selectWord 104 (selectWord 103 (fun _ ↦ 0x40f00c010040f004010040300401014050040100c010040a00c010040800401004030040124c030040100c010040100c010040506c010040300401020030040108c010040100c010040502801004030040100403004010281b0040100c010040a00c0100403004010040300401014050040100c010041200c01004080040100403004010143e0040100c010040100c01004050340100403004010580300401)
    (fun _ ↦ 0x48010040300401028030040100c010040100c01004050140100403004010500300401020010040100c010049500c0100403004010040300401014b80040100c010040800c010040a004010040300401014360040100c010041600c010040d00401004030040113c030040100c010040100c01004050140100403004010200300401048010040100c010040505001004030040100403004010340a0040100c01))
    (selectWord 105 (fun _ ↦ 0x40300401048510040100c010040f00c0100403004010040300401014050040100c010041b00c0100408004010040300401014310040100c010040100c01004050280100403004010d80300401064010040100c01004050140100403004011c40300401048010040100c010043400c0100403004010040300401014140040100c010040800c010041b0040100403004010140d0040100c010040100c010040a)
    (selectWord 106 (fun _ ↦ 0x40100c010049500c01004140040100403004013f0030040100c010040100c0100405014010040300401020030040111c010040100c010040508001004030040100403004010d8600040100c010041900c0100403004010040300401014050040100c010040a00c010040800401004030040103c030040100c010040100c010040503c0100403004010200300401080010040100c01004050bc010040300401)
    (fun _ ↦ 0xc01004050140100403004010280300401020010040100c010040f00c0100403004010040300401014160040100c010040800c010040d0040100403004010140a0040100c010040100c010040a24c010040300401028030040100c010040100c01004050140100403004010480300401020010040100c010041e00c0100403004010040300401014160040100c010042a00c010040a00401004030040101420)))))
    (selectWord 112 (selectWord 109 (selectWord 108 (fun _ ↦ 0x403004010040300401014050040100c010042f00c010040800401004030040114c030040100c010040100c01004050b00100403004010200300401028010040100c01004051300100403004010940300401048010040100c010040d00c0100403004010040300401014050040100c010040800c01004080040100403004010140d0040100c010040100c010042502801004030040104803004011c40100401)
    (fun _ ↦ 0x40103c030040100c010040100c01004050140100403004010280300401020010040100c01004050b001004030040100403004010140f0040100c010042800c0100416004010040300401014050040100c010045300c010040a00401004030040103c030040100c010040100c010040501401004030040102003004011e0010040100c010040519c01004030040100403004010801e0040100c010040a00c01))
    (selectWord 110 (fun _ ↦ 0x180010040100c010040f00c0100403004010040300401014050040100c010040800c010042c004010040300401014250040100c010040100c010040d0280100403004010500300401130010040100c01004050140100403004010280300401020010040100c010040d00c0100403004010040300401014310040100c010040800c01004120040100403004010140a0040100c010040100c010040a0340100403)
    (selectWord 111 (fun _ ↦ 0x40a00c0100408004010040300401094030040100c010040100c01004050b00100403004010200300401180010040100c010040503c01004030040100403004010281e0040100c010040a00c0100403004010040300401014050040100c010040d00c01004080040100403004011fc030040100c010040100c01004050500100403004010500300401028010040100c01004050580100403004010340300401)
    (fun _ ↦ 0x140100403004010500300401020010040100c010044200c01004030040100403004010140f0040100c010040800c0100419004010040300401014140040100c010040100c010042c050010040300401050030040100c010040100c01004050140100403004010500300401020010040100c010040503c01004030040100403004010500a0040100c010041200c010040d004010040300401014050040100c01))))
    (selectWord 114 (selectWord 113 (fun _ ↦ 0x40300401014050040100c010040f00c01004080040100403004010142a0040100c010040100c01004050340100403004010c403004010bc010040100c01004050c401004030040106c0300401028010040100c010041b00c0100403004010040300401014050040100c010040800c01004160040100403004010144a0040100c010040100c010045d1cc010040300401094030040100c010040100c0100405)
    (fun _ ↦ 0x40100c010040100c01004050140100403004010200300401020010040100c010040503c010040300401004030040103c0a0040100c010040d00c0100414004010040300401014050040100c010040a00c0100408004010040300401050030040100c010040100c010040506401004030040102003004010b0010040100c01004050280100403004010040300401028160040100c010040a00c010040300401))
    (selectWord 115 (fun _ ↦ 0xc010041900c0100403004010040300401014050040100c010040800c010046e0040100403004010140d0040100c010040100c010040a108010040300401028030040100c010040100c01004050140100403004010500300401020010040100c01004a200c01004030040100403004010140f0040100c010040800c010040a0040100403004010140d0040100c010041600c010040d0040100403004010ec03)
    (selectWord 116 (fun _ ↦ 0x40800401004030040103c030040100c010040100c0100405034010040300401020030040114c010040100c010040502801004030040100403004010481b0040100c010041b00c0100403004010040300401014050040100c010040a00c0100408004010040300401014160040100c010040100c0100405028010040300401080030040113c010040100c01004050140100403004010b0030040103c0100401)
    (fun _ ↦ 0x4010580300401020010040100c010041400c01004030040100403004010140f0040100c010042f00c010040a004010040300401014310040100c010040d00c0100425004010040300401058030040100c010040100c0100405014010040300401020030040103c010040100c010040503c01004030040100403004011580f0040100c010041900c0100403004010040300401014050040100c010040a00c01)))))))
    (selectWord 137 (selectWord 127 (selectWord 122 (selectWord 119 (selectWord 118 (fun _ ↦ 0x14050040100c010040800c01004080040100403004010140d0040100c010040100c010040f0280100403004010480300401034010040100c01004050140100403004010280300401020010040100c010041e00c01004030040100403004010141e0040100c010040800c010040d0040100403004010140a0040100c010040100c010040a050010040300401028030040100c010040100c01004050140100403)
    (fun _ ↦ 0x40100c010040501401004030040102003004010a8010040100c010040503c0100403004010040300401078420040100c01004a900c0100403004010040300401014050040100c010041e00c0100408004010040300401290030040100c010040100c01004050d00100403004010200300401028010040100c01004050d80100403004010940300401078010040100c010042300c0100403004010040300401))
    (selectWord 120 (fun _ ↦ 0xc0100403004010040300401014140040100c010040800c010042f0040100403004010140a0040100c010040100c010040a0340100403004014bc030040100c010040100c01004050140100403004011080300401020010040100c010040503c01004030040100403004010147b0040100c010043100c010042c004010040300401014120040100c010041400c010040a004010040300401080030040100c01)
    (selectWord 121 (fun _ ↦ 0x4030040114c030040100c010040100c01004051140100403004010200300401028010040100c01004050940100403004010780300401034010040100c010042c00c0100403004010040300401014050040100c010040800c01004250040100403004010141b0040100c010040100c010040d0280100403004010a80300401188010040100c01004050140100403004010280300401020010040100c010043b)
    (fun _ ↦ 0x401020010040100c01004050f801004030040100403004010140a0040100c010042000c0100445004010040300401014050040100c010040a00c01004080040100403004010a0030040100c010040100c01004050480100403004010200300401058010040100c010040506401004030040100403004010280f0040100c010040a00c0100403004010040300401014050040100c010040d00c010040800401))))
    (selectWord 124 (selectWord 123 (fun _ ↦ 0xc010040800c0100412004010040300401014420040100c010040100c010040f1ec0100403004010ec030040100c010040100c01004050140100403004010480300401020010040100c010044500c0100403004010040300401014140040100c010040800c0100414004010040300401014140040100c010040100c010041b0b0010040300401174030040100c010040100c010040501401004030040103c03)
    (fun _ ↦ 0x405064010040300401020030040106c010040100c010040502801004030040100403004010282f0040100c010040a00c0100403004010040300401014050040100c010046000c01004080040100403004010a0030040100c010040100c01004050340100403004012540300401028010040100c0100405050010040300401114030040111c010040100c010043600c01004030040100403004010140500401))
    (selectWord 125 (fun _ ↦ 0x4010040300401014120040100c010040800c010040a0040100403004010140d0040100c010040f00c010040f004010040300401034030040100c010040100c01004050140100403004010200300401020010040100c01004054a801004030040100403004010a00a0040100c010040d00c0100434004010040300401014050040100c010040a00c0100408004010040300401094030040100c010040100c01)
    (selectWord 126 (fun _ ↦ 0x147d0040100c010040100c01004051ec0100403004010b0030040103c010040100c01004050140100403004010ec030040106c010040100c010041200c0100403004010040300401014050040100c010040800c010042f004010040300401014230040100c010040100c01004a4080010040300401028030040100c010040100c01004050140100403004013840300401020010040100c010042a00c0100403)
    (fun _ ↦ 0x40100c01004052cc010040300401004030040103c0a0040100c010042000c0100403004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c010040503401004030040102003004010b0010040100c010040502801004030040100403004010283b0040100c010046000c0100403004010040300401014050040100c010040a00c0100408004010040300401)))))
    (selectWord 132 (selectWord 129 (selectWord 128 (fun _ ↦ 0xc010040f0040100403004010142c0040100c010040100c010040a0a8010040300401028030040100c010040100c01004050140100403004010340300401020010040100c010040f00c0100403004010040300401014120040100c01004b800c010040a0040100403004010141b0040100c010040d00c0100436004010040300401094030040100c010040100c0100405014010040300401020030040110801)
    (fun _ ↦ 0x403004010200300401028010040100c010040503c010040300401004030040103c310040100c010041600c0100403004010040300401014050040100c010041900c01004080040100403004010140d0040100c010040100c01004950280100403004010580300401034010040100c01004050140100403004010280300401020010040100c010043e00c0100403004010040300401014160040100c0100408))
    (selectWord 130 (fun _ ↦ 0x4010140d0040100c010041600c010040f0040100403004010142c0040100c010040f00c010040a004010040300401064030040100c010040100c01004050140100403004010200300401058010040100c01004050a801004030040100403004010482f0040100c010042500c0100403004010040300401014050040100c010041600c01004080040100403004010e4030040100c010040100c010040505801)
    (selectWord 131 (fun _ ↦ 0xc010040100c0100412028010040300401034030040103c010040100c01004050140100403004010280300401020010040100c010044500c01004030040100403004010141e0040100c010040800c01004340040100403004010140a0040100c010040100c010040a180010040300401028030040100c010040100c01004050140100403004010580300401020010040100c010040504801004030040100403)
    (fun _ ↦ 0x4050340100403004010040300401028310040100c010040a00c0100403004010040300401014050040100c010040f00c0100408004010040300401058030040100c010040100c01004052f00100403004010200300401028010040100c010040503c0100403004010640300401034010040100c010044f00c0100403004010040300401014050040100c010040800c01004160040100403004010141b00401))))
    (selectWord 134 (selectWord 133 (fun _ ↦ 0x40100403004010144a0040100c010040100c010040f03c01004030040103c030040100c010040100c01004050140100403004010a80300401020010040100c010040523001004030040100403004010140a0040100c010041400c0100423004010040300401014050040100c010046e00c010042f0040100403004010b0030040100c010040100c0100405014010040300401020030040103c010040100c01)
    (fun _ ↦ 0x1080300401028010040100c010040506c01004030040103c030040103c010040100c010047600c0100403004010040300401014050040100c010040800c010041e0040100403004010142c0040100c010040100c010041404801004030040132c030040100c010040100c01004050140100403004010280300401020010040100c010041600c01004030040100403004010140d0040100c010040800c0100458))
    (selectWord 135 (fun _ ↦ 0x40100c010040f00c010040f004010040300401014050040100c010040a00c0100408004010040300401058030040100c010040100c01004050d80100403004010200300401034010040100c010040502801004030040100403004010282a0040100c010040a00c0100403004010040300401014050040100c010041400c0100408004010040300401080030040100c010040100c0100405048010040300401)
    (selectWord 136 (fun _ ↦ 0xc010045d094010040300401028030040100c010040100c010040501401004030040103c0300401020010040100c010042a00c0100403004010040300401014200040100c010040800c010040a0040100403004010141b0040100c010044a00c0100414004010040300401034030040100c010040100c01004050140100403004010200300401020010040100c010040503401004030040100403004010480a)
    (fun _ ↦ 0x4030040100403004010280d0040100c010045d00c0100403004010040300401014050040100c010040a00c01004080040100403004010145b0040100c010040100c010040503c0100403004010f80300401100010040100c01004050140100403004010480300401028010040100c010041600c0100403004010040300401014050040100c010040800c0100414004010040300401014140040100c0100401))))))
    (selectWord 147 (selectWord 142 (selectWord 139 (selectWord 138 (fun _ ↦ 0x4010140f0040100c010041400c010042a00401004030040106c030040100c010040100c01004050140100403004010200300401078010040100c010040505801004030040100403004010340a0040100c010041600c0100412004010040300401014050040100c010040a00c0100408004010040300401034030040100c010040100c010040503c010040300401020030040103c010040100c010040502801)
    (fun _ ↦ 0xc4010040100c01004050140100403004010280300401020010040100c010041400c0100403004010040300401014200040100c010040800c010045b004010040300401014280040100c010040100c010040a0a0010040300401028030040100c010040100c01004050140100403004010340300401020010040100c010041200c0100403004010040300401014690040100c010041600c010040a0040100403))
    (selectWord 140 (fun _ ↦ 0x42a00c0100403004010040300401014050040100c010040f00c01004080040100403004010c4030040100c010040100c010040503c0100403004010200300401078010040100c01004050580100403004010040300401158280040100c010041200c0100403004010040300401014050040100c010042c00c01004080040100403004010142f0040100c010040100c010040502801004030040103c0300401)
    (selectWord 141 (fun _ ↦ 0x114010040300401028030040100c010040100c010040501401004030040103c0300401020010040100c01004050a801004030040100403004010140d0040100c010040f00c010040a0040100403004010140f0040100c010041200c010046e004010040300401144030040100c010040100c01004050140100403004010200300401108010040100c010040506c01004030040100403004010802a0040100c01)
    (fun _ ↦ 0x24c0300401080010040100c010046c00c0100403004010040300401014050040100c010040800c01004080040100403004010140f0040100c010040100c01004120280100403004010340300401048010040100c01004050140100403004010280300401020010040100c010042500c0100403004010040300401014250040100c010040800c010042f0040100403004010140a0040100c010040100c010040a))))
    (selectWord 144 (selectWord 143 (fun _ ↦ 0x40100c010041900c010040f004010040300401058030040100c010040100c01004050140100403004010200300401078010040100c01004050340100403004010040300401064140040100c010040a00c0100403004010040300401014050040100c010044c00c0100408004010040300401048030040100c010040100c010040503c0100403004010200300401028010040100c0100405034010040300401)
    (fun _ ↦ 0xc01004050140100403004010280300401020010040100c010040d00c01004030040100403004010140d0040100c010040800c01004420040100403004010140a0040100c010040100c0100423058010040300401064030040100c010040100c01004050140100403004010280300401020010040100c010040506401004030040100403004010140a0040100c010044c00c010041200401004030040101405))
    (selectWord 145 (fun _ ↦ 0x403004010040300401014050040100c010041600c0100408004010040300401108030040100c010040100c010040503c0100403004010500300401028010040100c01004050b001004030040103403004012a4010040100c010045d00c0100403004010040300401014050040100c010040800c01004340040100403004010142f0040100c010040100c010042004801004030040103c030040100c0100401)
    (selectWord 146 (fun _ ↦ 0x4010bc030040100c010040100c01004050140100403004010200300401020010040100c010040503401004030040100403004010c40a0040100c010041400c010040d004010040300401014050040100c010040a00c0100408004010040300401240030040100c010040100c010040503c0100403004010200300401034010040100c01004051140100403004010040300401028140040100c010040a00c01)
    (fun _ ↦ 0x28010040100c010042800c0100403004010040300401014050040100c010040800c010041b004010040300401014140040100c010040100c010042c08c010040300401100030040100c010040100c01004050140100403004011300300401020010040100c010041b00c01004030040100403004010141b0040100c010040800c010040a004010040300401014340040100c010040100c010041b0480100403)))))
    (selectWord 152 (selectWord 149 (selectWord 148 (fun _ ↦ 0x40a00c010040800401004030040103c030040100c010040100c01004050800100403004010200300401050010040100c010040502801004030040100403004010280d0040100c010040a00c0100403004010040300401014050040100c010042a00c01004080040100403004010140f0040100c010040100c010040503c0100403004010800300401048010040100c01004050c401004030040106c0300401)
    (fun _ ↦ 0x140100403004010780300401020010040100c010042300c0100403004010040300401014190040100c010040800c010040a004010040300401014140040100c010044700c010040d004010040300401048030040100c010040100c01004050140100403004010200300401058010040100c010040522401004030040100403004010340a0040100c010042c00c0100420004010040300401014050040100c01))
    (selectWord 150 (fun _ ↦ 0x40300401014050040100c010043900c0100408004010040300401014690040100c010040100c01004050280100403004010580300401094010040100c010040501401004030040105803004010c4010040100c010042a00c0100403004010040300401014200040100c010040800c0100425004010040300401014230040100c010040100c010040a06c010040300401028030040100c010040100c0100405)
    (selectWord 151 (fun _ ↦ 0x40100c010040100c01004050140100403004010200300401050010040100c010040530401004030040100403004010a03b0040100c010041900c0100403004010040300401014050040100c010043600c010040800401004030040103c030040100c010040100c010040506c0100403004010200300401050010040100c010040506c0100403004010040300401080120040100c010041400c010040300401)
    (fun _ ↦ 0xc010040f00c0100403004010040300401014400040100c010040800c010040d0040100403004010140a0040100c010040100c010040a0c4010040300401028030040100c010040100c01004050140100403004014a00300401020010040100c010041b00c0100403004010040300401014ab0040100c010041200c010040a004010040300401014120040100c010042300c01004190040100403004010ec03))))
    (selectWord 154 (selectWord 153 (fun _ ↦ 0x408004010040300401058030040100c010040100c010040508c0100403004010200300401028010040100c010040503401004030040108c030040106c010040100c010040d00c0100403004010040300401014050040100c010040800c01004080040100403004010140f0040100c010040100c010041602801004030040108003004010b0010040100c010040501401004030040102803004010200100401)
    (fun _ ↦ 0x4010280300401020010040100c01004050580100403004010040300401015280040100c010041200c0100425004010040300401014050040100c010043100c010040a00401004030040103c030040100c010040100c010040501401004030040102003004010bc010040100c01004051440100403004010040300401094250040100c010040a00c0100403004010040300401014050040100c01004ae00c01))
    (selectWord 155 (fun _ ↦ 0x14050040100c010040800c01004a2004010040300401014230040100c010040100c010040d0280100403004010c4030040100c010040100c01004050140100403004010280300401020010040100c010040d00c0100403004010040300401014280040100c010040800c01004160040100403004010140a0040100c010040100c010040a03401004030040108c030040100c010040100c01004050140100403)
    (selectWord 156 (fun _ ↦ 0x40100c010040506c0100403004010200300401094010040100c010040503c01004030040100403004010287b0040100c010040a00c0100403004010040300401014050040100c010040d00c010040800401004030040103c030040100c010040100c01004050f80100403004010500300401028010040100c0100405064010040300401034030040111c010040100c010040f00c0100403004010040300401)
    (fun _ ↦ 0x40d004010040300401014050040100c010040a00c01004080040100403004010a8030040100c01)))))))))

private def duration (n : ℕ) : ℕ :=
  (durationWords (n/128) >>> (10*(n%128))) % 1024


private def advance : ℕ → ℕ → ℕ
  | 0, n => n
  | t+1, n => advance t (fast n)

private theorem advance_eq (t n : ℕ) : advance t n = step^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [advance, fast_eq, ih, Function.iterate_succ_apply]

private def Target (n x : ℕ) : Prop :=
  if n%5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23

private def checkOrbit (i : ℕ) : Bool :=
  let n := i+1
  let x := advance (duration i) n
  if n%5 = 0 then x == 5 || x == 70 || (0 < x && x < n && x%5 == 0)
  else x == 2 || x == 23 || (0 < x && x < n && !(x%5 == 0))

private theorem orbit_spec {i : ℕ} (hc : checkOrbit i = true) :
    let n := i+1
    let x := step^[duration i] n
    Target n x ∨ (0 < x ∧ x < n ∧ (x%5 = 0 ↔ n%5 = 0)) := by
  dsimp only
  simp only [checkOrbit] at hc
  rw [advance_eq] at hc
  unfold Target
  split_ifs at hc ⊢ <;> simp_all [and_assoc]

private theorem orbitsCheckedB0 : Block checkOrbit 0 1024 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 0) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 64) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 128) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 192) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 256) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 320) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 384) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 448) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 512) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 576) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 640) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 704) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 768) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 832) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 896) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 960) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB16 : Block checkOrbit 1024 2048 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 1024) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1088) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 1152) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1216) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 1280) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1344) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 1408) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1472) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 1536) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1600) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 1664) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1728) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 1792) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1856) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 1920) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 1984) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB32 : Block checkOrbit 2048 3072 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 2048) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2112) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 2176) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2240) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 2304) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2368) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 2432) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2496) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 2560) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2624) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 2688) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2752) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 2816) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 2880) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 2944) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3008) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB48 : Block checkOrbit 3072 4096 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 3072) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3136) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 3200) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3264) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 3328) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3392) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 3456) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3520) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 3584) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3648) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 3712) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3776) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 3840) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 3904) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 3968) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4032) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB64 : Block checkOrbit 4096 5120 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 4096) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4160) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 4224) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4288) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 4352) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4416) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 4480) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4544) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 4608) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4672) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 4736) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4800) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 4864) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 4928) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 4992) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5056) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB80 : Block checkOrbit 5120 6144 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 5120) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5184) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 5248) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5312) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 5376) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5440) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 5504) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5568) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 5632) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5696) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 5760) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5824) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 5888) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 5952) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 6016) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6080) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB96 : Block checkOrbit 6144 7168 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 6144) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6208) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 6272) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6336) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 6400) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6464) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 6528) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6592) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 6656) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6720) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 6784) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6848) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 6912) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 6976) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 7040) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7104) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB112 : Block checkOrbit 7168 8192 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 7168) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7232) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 7296) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7360) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 7424) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7488) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 7552) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7616) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 7680) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7744) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 7808) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 7872) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 7936) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8000) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 8064) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8128) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB128 : Block checkOrbit 8192 9216 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 8192) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8256) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 8320) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8384) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 8448) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8512) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 8576) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8640) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 8704) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8768) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 8832) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 8896) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 8960) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9024) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 9088) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9152) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB144 : Block checkOrbit 9216 10240 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 9216) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9280) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 9344) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9408) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 9472) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9536) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 9600) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9664) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 9728) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9792) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 9856) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 9920) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 9984) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10048) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 10112) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10176) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB160 : Block checkOrbit 10240 11264 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 10240) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10304) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 10368) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10432) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 10496) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10560) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 10624) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10688) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 10752) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10816) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 10880) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 10944) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 11008) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11072) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 11136) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11200) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB176 : Block checkOrbit 11264 12288 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 11264) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11328) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 11392) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11456) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 11520) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11584) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 11648) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11712) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 11776) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11840) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 11904) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 11968) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 12032) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12096) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 12160) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12224) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB192 : Block checkOrbit 12288 13312 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 12288) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12352) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 12416) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12480) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 12544) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12608) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 12672) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12736) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 12800) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12864) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 12928) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 12992) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 13056) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13120) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 13184) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13248) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB208 : Block checkOrbit 13312 14336 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 13312) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13376) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 13440) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13504) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 13568) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13632) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 13696) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13760) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 13824) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 13888) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 13952) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14016) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 14080) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14144) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 14208) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14272) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB224 : Block checkOrbit 14336 15360 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 14336) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14400) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 14464) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14528) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 14592) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14656) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 14720) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14784) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 14848) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 14912) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 14976) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15040) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 15104) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15168) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 15232) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15296) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB240 : Block checkOrbit 15360 16384 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 15360) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15424) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 15488) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15552) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 15616) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15680) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 15744) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15808) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 15872) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 15936) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 16000) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16064) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 16128) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16192) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 16256) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16320) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB256 : Block checkOrbit 16384 17408 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 16384) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16448) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 16512) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16576) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 16640) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16704) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 16768) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16832) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 16896) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 16960) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 17024) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17088) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 17152) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17216) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 17280) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17344) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB272 : Block checkOrbit 17408 18432 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 17408) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17472) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 17536) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17600) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 17664) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17728) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 17792) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17856) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 17920) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 17984) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 18048) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18112) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 18176) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18240) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 18304) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18368) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB288 : Block checkOrbit 18432 19456 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 18432) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18496) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 18560) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18624) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 18688) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18752) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 18816) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 18880) (k := 64) (p := checkOrbit) (by decide +kernel)))))
    (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 18944) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19008) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 19072) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19136) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 19200) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19264) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 19328) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19392) (k := 64) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsCheckedB304 : Block checkOrbit 19456 20000 :=
  (joinBlocks (joinBlocks (joinBlocks (every_ok (a := 19456) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19520) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 19584) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19648) (k := 64) (p := checkOrbit) (by decide +kernel))))
    (joinBlocks (joinBlocks (every_ok (a := 19712) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19776) (k := 64) (p := checkOrbit) (by decide +kernel)))
    (joinBlocks (every_ok (a := 19840) (k := 64) (p := checkOrbit) (by decide +kernel))
    (joinBlocks (every_ok (a := 19904) (k := 64) (p := checkOrbit) (by decide +kernel))
    (every_ok (a := 19968) (k := 32) (p := checkOrbit) (by decide +kernel))))))

private theorem orbitsChecked : ∀ n < 20000, checkOrbit n = true :=
  coversZero (joinBlocks (joinBlocks (joinBlocks (joinBlocks orbitsCheckedB0 orbitsCheckedB16) (joinBlocks orbitsCheckedB32 (joinBlocks orbitsCheckedB48 orbitsCheckedB64))) (joinBlocks (joinBlocks orbitsCheckedB80 orbitsCheckedB96) (joinBlocks orbitsCheckedB112 (joinBlocks orbitsCheckedB128 orbitsCheckedB144)))) (joinBlocks (joinBlocks (joinBlocks orbitsCheckedB160 orbitsCheckedB176) (joinBlocks orbitsCheckedB192 (joinBlocks orbitsCheckedB208 orbitsCheckedB224))) (joinBlocks (joinBlocks orbitsCheckedB240 orbitsCheckedB256) (joinBlocks orbitsCheckedB272 (joinBlocks orbitsCheckedB288 orbitsCheckedB304)))))


private theorem basin {n : ℕ} (hp : 0 < n) (hb : n ≤ 20000) :
    ∃ t : ℕ, Target n (step^[t] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨i,rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
    obtain htarget | ⟨hpos,hlt,hmod⟩ := orbit_spec (orbitsChecked i (by omega))
    · exact ⟨_,htarget⟩
    · obtain ⟨t,ht⟩ := ih _ hlt hpos (by omega)
      refine ⟨t+duration i, ?_⟩
      rw [Function.iterate_add_apply]
      unfold Target at ht ⊢
      simpa only [hmod] using ht

theorem OMA.solution : OMA.R_oeis_a399721_R2.H1 := by
  intro n hn hmax
  exact basin hn hmax
