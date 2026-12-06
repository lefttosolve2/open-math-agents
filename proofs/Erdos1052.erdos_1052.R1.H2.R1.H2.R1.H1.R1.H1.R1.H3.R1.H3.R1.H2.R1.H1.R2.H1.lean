import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R2
/- References:
Repository proof OeisA238585.conjecture_2.R1.H1, trialPrime_iff (2026).
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA238585.conjecture_2.R1.H1.lean
-/

namespace OMA.Sieve1052

def P (z : ℕ) := (z^2+1)/2
def W (z : ℕ) := ((z-1)/2)^2+(z-1)/2+1
def small : List ℕ := [2,3,5,7,19,31,223,991,1783]
def seeds : List ℕ := [3,5,7,19,31,223,991,1783]
def exps : List ℕ := [15,45,63,75,99,105]
def value (z t : ℕ) (S : Finset ℕ) :=
  (P z + 1) * (z^(2*t)+1) * (∏ r ∈ S, (r+1))

def goal (z t : ℕ) : Prop :=
  t ≠ 45 ∧ t ≠ 105 ∧ (t = 63 → z = 17989) ∧ (t = 99 → z = 48481) ∧
    (t = 75 → z ∈ ([2731,190369] : List ℕ)) ∧
    (t = 15 → z ∈ ([2731,21589,32941,60161,163981,190369] : List ℕ))

instance (z t : ℕ) : Decidable (goal z t) := by unfold goal; infer_instance

structure Constraints (z t : ℕ) (D : Finset ℕ) : Prop where
  primeZ : z.Prime
  primeP : (P z).Prime
  factors : ∀ q : ℕ, q.Prime → q < 1899 → q ∣ W z →
    (q=19 ∨ q=991 ∨ q=1783) ∧ ¬ q^2 ∣ W z
  allowed : ∀ q ∈ D, q < 1899 → q ∈ small
  base : ∀ q ∈ seeds, q ∈ D
  force : ∀ q : ℕ, q.Prime → q ≠ 2 → q < z →
    (q ∣ value z t D → q ∈ D) ∧ ¬ q^2 ∣ value z t D

def Good (z : ℕ) := ∀ t ∈ exps, ∀ D, Constraints z t D → goal z t

def cut (z q : ℕ) : Bool :=
  decide (1 < q ∧ q < z ∧ q ∣ z) ||
  decide (1 < q ∧ q < P z ∧ q ∣ P z) ||
  decide (q < 1899 ∧ q ∣ W z ∧ (¬(q=19 ∨ q=991 ∨ q=1783) ∨ q^2 ∣ W z) ∧ q.Prime)

theorem cut_sound {z q : ℕ} (h : cut z q = true) : Good z := by
  intro t ht D c
  simp only [cut, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨a,b,d⟩ | ⟨a,b,d⟩) | ⟨b,d,f,p⟩)
  · exact False.elim ((c.primeZ.eq_one_or_self_of_dvd q d).elim (by omega) (by omega))
  · exact False.elim ((c.primeP.eq_one_or_self_of_dvd q d).elim (by omega) (by omega))
  · obtain ⟨ok, ns⟩ := c.factors q p b d
    exact False.elim (f.elim (fun h => h ok) ns)

def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hs hdvd => ?_⟩
    rcases h d (by omega) with hl | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => or_iff_not_imp_left.mpr (fun hl hmod => ?_)⟩
    exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

def chain (z t : ℕ) (S : Finset ℕ) : List ℕ → Bool
  | [] => decide (goal z t)
  | q :: qs =>
    decide (q < z ∧ q ≠ 2 ∧ trialPrime q = true ∧ q ∣ value z t S) &&
    (decide (q^2 ∣ value z t S ∨ (q < 1899 ∧ q ∉ small)) || chain z t (insert q S) qs)

theorem chain_sound {z t D} (c : Constraints z t D) (qs : List ℕ) :
    ∀ S ⊆ D, chain z t S qs = true → goal z t := by
  induction qs with
  | nil => simpa [chain] using (fun (S : Finset ℕ) (_ : S ⊆ D) (h : goal z t) => h)
  | cons q qs ih =>
    intro S sub h
    simp only [chain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt, ne, prime, dv⟩, rest⟩ := h
    have div : value z t S ∣ value z t D := Nat.mul_dvd_mul_left _
      (Finset.prod_dvd_prod_of_subset S D (fun r => r+1) sub)
    obtain ⟨inside, sq⟩ := c.force q ((trialPrime_iff q).mp prime) ne lt
    have mem := inside (dv.trans div)
    rcases rest with (s | ⟨l, bad⟩) | next
    · exact False.elim (sq (s.trans div))
    · exact False.elim (bad (c.allowed q mem l))
    · exact ih _ (Finset.insert_subset mem sub) next

def row (z : ℕ) (cs : List (List ℕ)) :=
  (exps.zip cs).all (fun p => chain z p.1 seeds.toFinset p.2)

theorem row_sound {z : ℕ} {cs : List (List ℕ)}
    (len : cs.length = exps.length) (h : row z cs = true) : Good z := by
  intro t ht D c
  have cover : t ∈ (exps.zip cs).map Prod.fst := by
    rw [List.map_fst_zip] <;> first | exact ht | omega
  obtain ⟨⟨_, qs⟩, mem, rfl⟩ := List.mem_map.mp cover
  exact chain_sound c qs _ (fun q hq => c.base q (List.mem_toFinset.mp hq)) (List.all_eq_true.mp h _ mem)

def scan (z step bits : ℕ) (extra : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (if bits % 262144 = 0 then decide (z ∈ extra) else cut z (bits % 262144)) &&
      scan (z+step) step (bits/262144) extra n

theorem scan_sound {step : ℕ} {extra : List ℕ} (rest : ∀ z ∈ extra, Good z) (n : ℕ) :
    ∀ z bits, scan z step bits extra n = true → ∀ i < n, Good (z+i*step) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro z bits h i hi
    simp only [scan, Bool.and_eq_true] at h
    obtain ⟨h, tail⟩ := h
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      split at h
      · exact rest _ (of_decide_eq_true h)
      · exact cut_sound h
    | succ i =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm z (i*step) step]
      exact
        ih (z+step) (bits/262144) tail i (by omega)



def Span (r a b : ℕ) := ∀ k, a ≤ k → k < b → Good (r+k*30)

theorem block {r a n bits : ℕ} {extra : List ℕ}
    (rest : ∀ z ∈ extra, Good z) (h : scan (r+a*30) 30 bits extra n = true) :
    Span r a (a+n) := by
  intro k lo hi
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lo
  simpa only [Nat.add_mul, Nat.add_assoc] using
    scan_sound rest n (r+a*30) bits h i (by omega)

theorem join {r a b c : ℕ} (l : Span r a b) (h : Span r b c) : Span r a c := by
  intro k lo hi
  by_cases hk : k < b
  · exact l k lo hk
  · exact h k (by omega) hi

set_option maxRecDepth 4096 in
theorem row2731 : Good 2731 :=
  row_sound (cs := [[], [2557, 1279], [421], [], [2557, 1279], [421]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row3391 : Good 3391 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row4021 : Good 4021 :=
  row_sound (cs := [[3001, 79], [73], [29], [701], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row4561 : Good 4561 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row5851 : Good 5851 :=
  row_sound (cs := [[401], [37], [37], [101], [37], [401]]) (by decide) (by decide +kernel)

theorem blk1_88 : Span 1 88 216 := by
  apply block (n := 128) (bits := 0xdb400070001c00070003400d300034004f0001c00070001c002500034000b0009400110001c000d0005c00670000000430001c00070002c000d000d4004f0007c00070001c000700044002b000ac000b000a40007000bc001f000ec001700074000d0001c00070002c00470003400110001c00070010c005900094004900034000b0001c001f005ec000d0031c00000005c00070004400b50002c000d0004c001d0001c000700034002b000ac00290001c00070001c0000000340011000f4002f0001c00170009400130002c003d0001c00070001c000d00e5c000d000f4003b0001c000b00000000d0012403b90001c00070003401510005c00650002c00070001c0007000340011000a4002b0001c00070001c000b000000025000340013) (extra := [2731, 3391, 4021, 4561, 5851])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row2731
    · exact row3391
    · exact row4021
    · exact row4561
    · exact row5851
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row8761 : Good 8761 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row9631 : Good 9631 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_216 : Span 1 216 344 := by
  apply block (n := 128) (bits := 0xa4001f0003400650001c00070004400110004c000b0018400070001c006d002d4000d0009400070001c00070002c001f00000000d0004400070001c001300034003d00034000b0001c0047001240061000f400490001c00070001c000d0002c001f0019c00070001c0053000d4000d000ec00000001c000700034016f0013c00110004400070001c000700034001f0002c00130001c000700094000d006c40025000bc00070001c000b000ac0017000340059000340007000a4001d0004c000d0002c00070001c0007000f4009d00044000d0007c00070001c000b00034006d0005c00350001c00130011c00250003400490002c00070001c000d0007400430003400070001c0007000ac000b00094000d0004c00070001c001f00044000d) (extra := [8761, 9631])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row8761
    · exact row9631
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row10711 : Good 10711 :=
  row_sound (cs := [[241], [37], [29], [241], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row10891 : Good 10891 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk1_344 : Span 1 344 472 := by
  apply block (n := 128) (bits := 0x34003b0102400130010c000b0001c000700074005304da40025000bc00070001c02f50002c00350003400470001c00170004c06f100034001f0003400070001c005900194002b000ac00110001c00670007c001d0002c000d0010c0007000f400890005c0025000a400070001c000b00044002500034011b0001c00070001c000d00994002f0002c00070001c0007002d4000d000740011001ac0007000d4000b00964000d000ac006d0001c00070003400130003401330002c00070004400250003400290009400490001c000d0014c000b014bc001d0001c00070004c000d0004400110037c003d0001c004f000bc004300000000d0001c00070001c001700000000b000ac000d0001c003b00cf407510009400350007400070002c01c9) (extra := [10711, 10891])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row10711
    · exact row10891
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row15091 : Good 15091 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row15331 : Good 15331 :=
  row_sound (cs := [[2053, 13], [37], [29], [401], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row15901 : Good 15901 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row17851 : Good 17851 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_472 : Span 1 472 600 := by
  apply block (n := 128) (bits := 0x1c00070001c000d0000000470003400070001c001f000a4000d0002c00970001c00070001c001303ff4000d0007400070001c000b0003400110004c0083000940007000ac002500034009d0002c00070001c000d00cf400350007c003d0004400070001c000b000bc0061000f4001d0001c00290003400c10014c00130002c00070001c00110019c000d00094000d0001c002500074000b001640000000ec000700184002b0004c004f0003400070001c00070005c000d0007c00710001c00070001c009d00000000b0030400070001c0011001b4004f00000000d0001c00070002c00430003400170003400070001c001d027f4003d00044000b0004c00070001c000d000ac002b0025c00070001c00070002c000d007cc1f510005c0007) (extra := [15091, 15331, 15901, 17851])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row15091
    · exact row15331
    · exact row15901
    · exact row17851
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row19501 : Good 19501 :=
  row_sound (cs := [[673], [37], [37], [101], [37], [281]]) (by decide) (by decide +kernel)

theorem blk1_600 : Span 1 600 728 := by
  apply block (n := 128) (bits := 0x4400170001c0007001b4002500184000d0002c000d0001c00070004c001f0003400290014c000700164000b00034003b0003400070001c00070046c000d0010c002b0002c000700074002f00044000d002d4007f0001c000700034000b00094000d0007c00070001c00170003400e50004c00110001c0049000f4001f000a4008b0001c00070001c000d0011c000b0007c00070001c00070004400130005c002b000ac00070002c001f01a1400000018400070001c000700094008b00194000b0001c00070004c000d0007406a10003400170001c00430002c0029001c400530003400070004400610013c000d0007c000b0001c0007001ac000d0c6c4000d000d400070005c001f0002c00110004400070001c00070013c006d00034002f) (extra := [19501])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row19501
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row24151 : Good 24151 :=
  row_sound (cs := [[41], [41], [73], [41], [73], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row25621 : Good 25621 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_728 : Span 1 728 856 := by
  apply block (n := 128) (bits := 0x1c4000000274001d0002c00070001c000d0004400110019400070001c00070005c000b00224001f0001c00070003400830010c006d001ac00250001c0007000ac002b000d4003b0001c00070001c0049013fc000b001fc00070001c00070004400110007400130003400070002c002900000000d001fc00070001c00070007400590010c000b0004400070009415cd0004c0089001b4002f0001c00070002c002b00034001d0001c00070001c001100044001f00034000b0001c001300094000d002d4000d0001c0007000ec016f0002c000d0004400970001c000700034002500034023b0004c00070001c00490005c26dd0012400070001c000d0004400710002c00950001c00070001c00470010c00130003400070001c000b000340011) (extra := [24151, 25621])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row24151
    · exact row25621
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row26041 : Good 26041 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row26821 : Good 26821 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row27091 : Good 27091 :=
  row_sound (cs := [[61], [61], [337], [61], [397], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row27271 : Good 27271 :=
  row_sound (cs := [[7741, 7], [37], [29], [601], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row27691 : Good 27691 :=
  row_sound (cs := [[73], [37], [37], [73], [37], [73]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row27751 : Good 27751 :=
  row_sound (cs := [[281], [181], [29], [281], [89], [29]]) (by decide) (by decide +kernel)

theorem blk1_856 : Span 1 856 984 := by
  apply block (n := 128) (bits := 0x1c00110004c000d0005c000d0001c00070001c01f300034000b000f400070001c00710010c00490003400110029c00070002c0053004e400290003400170001c0007001b4000d0019c000b0011c00070001c006500124007f0004c003b0001c00070002c006b0003400430001c00070005c00c100044007f000bc000b0001c000d00000001300000008b0001c00070013c000d0002c24dd0018400110001c00070025c001700000000d0001c00070004c002500000000d00094000d0001c001d0004400490002c00000012400070001c00490025400970003400130001c000b000ec002f0004400110001c00070014c0029001b4000d0002c00070001c002b0007400000004c000d0001c000700044000b00034004f0034c00070001c003d) (extra := [26041, 26821, 27091, 27271, 27691, 27751])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row26041
    · exact row26821
    · exact row27091
    · exact row27271
    · exact row27691
    · exact row27751
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row30631 : Good 30631 :=
  row_sound (cs := [[3301, 13], [37], [37], [101], [37], [113]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row32941 : Good 32941 :=
  row_sound (cs := [[], [109], [29], [101], [109], [29]]) (by decide) (by decide +kernel)

theorem blk1_984 : Span 1 984 1112 := by
  apply block (n := 128) (bits := 0x9400070001c000d000f4001f05134000b0001c000700044003d0099400000007c00830001c00170002c00b50011c00350009400070001c001f000ac0011005ec000b0001c000700fd4003d0013c00130001c00070001c001d0002c002f0003400b30001c00070016400890106c00970022c00070001c000d0004c000d0007c00670001c00250003400110002c0017001940007001ac001f00034002b000ac00290001c000b000d400490003400430004400070001c000d004e4000d0002c00070001c001f000bc000d0000000470004c000700034000b00094001d0007c00610001c009d00034018d001b4000d0002c00070001c0017000ec001300044004f0001c0007004e4000b0007c00c50003400070001c00c100184000d000740035) (extra := [30631, 32941])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row30631
    · exact row32941
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row35311 : Good 35311 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_1112 : Span 1 1112 1240 := by
  apply block (n := 128) (bits := 0x12c4000d00044000b0001c00070011c001700184000d0001c00070020c00670002c00a300034003d0001c001100044015d0007400bf0001c00070025c000d000bc001f0004c00070001c00610007400290002c006d00224000700034007f000940035000d400710001c000b00034001301d2c001d00254000700124007f000f400490002c00070001c003b00000004f00034008b0003400070004c000b0004400430027400070001c002f0005c0047000f4000d0002c00070019c004f0003400590004400110001c000700034000b00034042d0001c0007000d4000d0009400170003400070001c00ad00044000d0004c00430001c00070001c002b000ac000b0030400070001c0029000340a3d000ec00110005c00070002c0013000340049) (extra := [35311])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row35311
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row39901 : Good 39901 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row40771 : Good 40771 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

theorem blk1_1240 : Span 1 1240 1368 := by
  apply block (n := 128) (bits := 0x1c006b0007c00970019c001d0001c00070000000830002c00110003400070001c002f000940065009dc00250001c000b0007c003d000ac000d0001c00070004400890003400950002c001f0001c0059001240000000340049000a40007001fc000b0004c00110003400c70001c000700a0c000d000a4004f0002c0007000940049002b4000d001c400070001c001300034000b0005c002b0001c00070029c003b00034004f0031c00530001c000d0004400110004400290004c0007000f4000d00304000b0088c00170001c0007000740025002d4001f0004400070002c006d0046c00130034c000d0001c00070007c0067001ac000b000ac00070005c001100b8c001f0003400070001c00070002c001d000a4003d0016400070007c0025) (extra := [39901, 40771])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row39901
    · exact row40771
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row44041 : Good 44041 :=
  row_sound (cs := [[661], [181], [29], [401], [661], [29]]) (by decide) (by decide +kernel)

theorem blk1_1368 : Span 1 1368 1496 := by
  apply block (n := 128) (bits := 0x1c0007000bc0011000a4000d0002c00070001c006d0003400d30073c00ad0027400070001c000b0012400d30004400070001c000d000ac000d0007c00000002c00070001c00a701a140017000d400070001c001100034000b0be0400b50001c000700194002900074000d0007c000d0001c0007001b4001100044050b0005c00070004c004300034000b0003400070001c0007000ac000d0007c00b30001c00070002c002500164000d0009400130001c001700034003b0013c000b0001c0007000a40035000340011000f400490001c00070002c00610004c003d0001c00070001c000d0005c000d00074000b0001c0007000ac002b0009400650001c00070003400130002c0595001b400070001c00070004400110163c00170010c0007) (extra := [44041])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row44041
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row45361 : Good 45361 :=
  row_sound (cs := [[61], [61], [109], [61], [109], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row48481 : Good 48481 :=
  row_sound (cs := [[241], [241], [2017, 1009], [241], [], [241]]) (by decide) (by decide +kernel)

theorem blk1_1496 : Span 1 1496 1624 := by
  apply block (n := 128) (bits := 0x5c00250002c00070001c01330022c00000003400290001c008900044000b005440013000940007002cc00250019c000d000ac00170001c00bf0003400b5001b400110001c0007000ec007100034000b000bc00070001c0007001b4001f00034006b001fc00070002c000d00574000d000a400070001c00130019c000d000d4000b00074000700034001f000340011000ac002b0001c00070002c00170012400650004c00070001c000d0012400c700034000b0001c00070014c002f0010c00970003400070001c003d0002c00130005c00c50001c0007000f4001100044000d0001c00070001c001f0031c02950011c00070001c00350004c00000002c005900044000700074000d0028c008b0010c00070001c000b00094000d001840025) (extra := [45361, 48481])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row45361
    · exact row48481
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row48751 : Good 48751 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row49531 : Good 49531 :=
  row_sound (cs := [[101], [101], [197], [101], [89], [101]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row49801 : Good 49801 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row50821 : Good 50821 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row51691 : Good 51691 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row52081 : Good 52081 :=
  row_sound (cs := [[241], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row52321 : Good 52321 :=
  row_sound (cs := [[41], [41], [113], [41], [2341, 1171], [41]]) (by decide) (by decide +kernel)

theorem blk1_1624 : Span 1 1624 1752 := by
  apply block (n := 128) (bits := 0x20c000d0022400e500044000700034000000034000b0004c00070001c00170007c00000010c000d0001c00070002c0011000ac002f0031400350001c000700000001300094000b0003400070001c00610005c000d0004400070001c001d0002c000d0014c000d0001c00070004c00f100034008900124000b0001c00110034c00000003400170018400070001c00590002c001f0003400130001c000700074000d0004400250001c00070007c00b5000d40067005ec00070001c00a30003400970002c001f0001c00070001c00000011c009d00bbc00070001c000b00194001d00000003b000f400070001c001300044001f0002c00070001c000700994009d0010c000d002d400070001c000b0029c004f00044000d0001c0007000000053) (extra := [48751, 49531, 49801, 50821, 51691, 52081, 52321])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row48751
    · exact row49531
    · exact row49801
    · exact row50821
    · exact row51691
    · exact row52081
    · exact row52321
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row52861 : Good 52861 :=
  row_sound (cs := [[61], [61], [449], [61], [89], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row54001 : Good 54001 :=
  row_sound (cs := [[26041, 29], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row54181 : Good 54181 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row54601 : Good 54601 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row56041 : Good 56041 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_1752 : Span 1 1752 1880 := by
  apply block (n := 128) (bits := 0x1c00670043c001700034000b0014c00070001c000d000bc00000013c00110001c00070002c000d0007c0029000ac00070001c006d0004c000d0005c000b0001c000700034021d0013c01750001c00070001c00490002c0097000f400430001c000d0097c000d001fc00110028c00070009400ad000ec001d000f400070001c002f0003400000002c000d0004c0007000440011001b402d700c4c000d0001c000b0005c00000003400c10001c00070011c00000007c00110002c00070001c006b000f40025005440053002fc00070001c000b00074000d0025400c10001c00070004c002900164000d0002c0007000ac002b00034006d00124001d0001c000700454000b0038c00000005c0007001c4000d0007c008b0009400650001c0007) (extra := [52861, 54001, 54181, 54601, 56041])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row52861
    · exact row54001
    · exact row54181
    · exact row54601
    · exact row56041
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row57331 : Good 57331 :=
  row_sound (cs := [[281], [37], [29], [281], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_1880 : Span 1 1880 2008 := by
  apply block (n := 128) (bits := 0x4c000b0001c003b0010c0011002b4001d0001c0007002d400e90002c00a300fc4000d0001c00e3000ac0013000340241000440007000a400610019c00bf0003400070001c000700304000d0002c00430007400070004c001100044000d0029c00070001c000b00034007f00074000d0001c000700164001f00034009d0002c00130001c0007000f4004f0005c002b0011c00070001c000b000d400350009400f10001c00110004400950004c00df0002c000700034004f0027400c50007c00170001c000700034000b00044002f0012400070007400130000000610003400070001c00d30010c00ef00094002b0003400070005c00d300304000b0022c00070001c001f072d400c7000a4000d0001c00070002c001d0004400830007c0007) (extra := [57331])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row57331
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row61141 : Good 61141 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row63781 : Good 63781 :=
  row_sound (cs := [[401], [181], [29], [101], [877], [29]]) (by decide) (by decide +kernel)

theorem blk1_2008 : Span 1 2008 2136 := by
  apply block (n := 128) (bits := 0x3400490016400a70001c00070005c00250002c00000009400070001c000d00044001f0025c00070001c000b001ac000d0012400a30001c0007000342fed0003400170002c00110001c00130003400fb000740071000d400070001c000b0928403f50003400070001c00250004400110011c00670002c00070025404ff00184001f01174003d0001c002b000ac000b00044000d0001c00070001c0025000a40013000ec00070001c00170037c001d0003400ad0001c000700044000d00094000b0003400070001c00070004c000d000d401150001c00070002c00000005c001100044008b0001c000700034002b00074000b0001c00070013c002900224003d00e2c00070001c000d0002c001f000f400170020c00070001c002f00124006b) (extra := [61141, 63781])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row61141
    · exact row63781
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row64231 : Good 64231 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row64921 : Good 64921 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_2136 : Span 1 2136 2264 := by
  apply block (n := 128) (bits := 0x1c004f00074000d0002c00070001c0035000d4001300404000d0001c0007001b4000b00034002b000bc00170001c0007000340011000342c810002c00070004c000d0007c001d0003400950001c00070011c000b00194000d0004400070005c017b005d4000d0038c00130001c007f00034010d001c400490001c00070012400110014c000b00074001f0001c000d0009400170004c00250001c00070002c000d0007c00110004400290001c00070003400f10013c000b000ec00070001c0013003c400610005c000d0001c00110002c00f10003400c10001c00070001c00000013c002500034000b0001c00650028c00470004400110001c0007000bc00350002c000d000a400070001c0083003bc00b30000000130001c0007000f4009d) (extra := [64231, 64921])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row64231
    · exact row64921
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row68071 : Good 68071 :=
  row_sound (cs := [[8221, 4111, 257], [73], [29], [101], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row68821 : Good 68821 :=
  row_sound (cs := [[1021], [181], [197], [101], [661], [197]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70981 : Good 70981 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_2264 : Span 1 2264 2392 := by
  apply block (n := 128) (bits := 0x2c00070001c001f0004c002f0022400250001c000d000f4000b002540013000740007000ac00430088c63e90014c00610001c00130187c00000028c000d0001c000700304006500044000b0007c000d0001c0007001240029003ec00250004c00070002c001f0018400250003400110001c0007000bc000d0007c000b0001c00070001c002b000ac000d001ac00d30001c001f0002c0071000a4000d002cc00070007400c50003402a10031c000b0001c008b0004c0025000d400110010c00070001c000d0002c000d0012400070001c004700224000d0007c00000001c0007000340017000ac00530106400070001c00070003400df0002c00490001c00070001c00250020c00110004c00070001c000b0000000710005c009d000340007) (extra := [68071, 68821, 70981])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row68071
    · exact row68821
    · exact row70981
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row72211 : Good 72211 :=
  row_sound (cs := [[181], [37], [37], [181], [37], [181]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row74551 : Good 74551 :=
  row_sound (cs := [[241], [181], [29], [241], [2593, 1297], [29]]) (by decide) (by decide +kernel)

theorem blk1_2392 : Span 1 2392 2520 := by
  apply block (n := 128) (bits := 0x13c00610001c00070031400c700044000b0011c01010001c00430003411d10037c002b000f400070002c00b30003400250005c00670001c000700074001f00034000b0016400070001c000d00000000d0028c00130001c002f0002c00110010c003b000a40007000340043007cc001f000d4000b0001c00a700034001d0004c00e90004400070001c00250002c01250003400530001c00070005c001f000f4010f0003400070001c001100044003d0010c00470001c0007001c4006b0002c000d000bc00070001c001f0003400170004400490001c000b00274002900034004f0007c0007000ec000d000d400350002c010d0001c00110073c000d0000000130005c00070001c000b001b400590007c00070001c0007000340011000440493) (extra := [72211, 74551])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row72211
    · exact row74551
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row76831 : Good 76831 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row77491 : Good 77491 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row78511 : Good 78511 :=
  row_sound (cs := [[997], [997], [29], [101], [397], [29]]) (by decide) (by decide +kernel)

theorem blk1_2520 : Span 1 2520 2648 := by
  apply block (n := 128) (bits := 0x3400a300124000b0009400070001c0025000a4001d00034001f0001c00130002c0119000440115000340007000d4001d000f4000d068b4000b0001c0053001b4003d00000000d0004c00070045400170002c00290007400070001c00250007c98090003400fb0001c00070019c0029000440013001fc003b0001c0007000ac000d0002c000d0001c00070001c0025000000047001fc00110001c000b00034006d0010c001f0001c000700224063d00094001d0002c00170001c000d0004400650000001390001c0007000a4000b0069400c1002fc00070001c00710025c002b000ac00110002c00070005c003d0031c00b50004c000d0001c0007000ec000b0003400250001c0007000440095000bc12d10003400070001c001d000d40013) (extra := [76831, 77491, 78511])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row76831
    · exact row77491
    · exact row78511
  · decide +kernel

theorem blk1_2648 : Span 1 2648 2776 := by
  apply block (n := 128) (bits := 0x1c00070005c000d000ec03a90001c00070004400110002c0065000ac00290001c001f000340061001ac00590001c00070001c01190003400110007c00130001c000d0010c00bf0002c00d30001c00070001c000d00274004f0003400070001c000b00b8c00650004c00df0005c00070007400470025c007f0002c000d0001c0049000940011000bc00250031c00070001c000b0010c00890003400070001c00170014c006700acc00130002c00070001c001d003a4000d002b400070001c000700034000b0007c003d001b400070001c0011000340025002cc00070001c002b000ac07090003400130038c00070001c000d00074000b0004400e50001c000700184000d003c400170013c00070002c00590004c00f1000a4006b0001c0011) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row83341 : Good 83341 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_2776 : Span 1 2776 2904 := by
  apply block (n := 128) (bits := 0x44000d0001c00130007400e30002c011b0001c0007003940035000ac01150003400170001c000b000a4001f00e5c001d0004c00070001c000d03794000d0002c00970001c000700034001d00044008b0001c00070005c000b0003400130012400ef0001c00b30037c002f0018400a30002c00070001c000d001fc002b000ac00070001c00290004c000b000740295000d400070003400110004400110007c00070001c003b0003400250046c00950001c00070001c001f006dc000b0005c00110001c00070013c055d00034001d0003400070002c003d0010c000d0004c00070001c00070004400a70020c000b0001c00070011c006d000343c350007c00070001c00070002c00130003400110007400070001c000d0041c000000034000b) (extra := [83341])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row83341
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row87751 : Good 87751 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_2904 : Span 1 2904 3032 := by
  apply block (n := 128) (bits := 0x14bc000d0002c00070001c00170025c01010016400110001c000700034000b0028c00250007400130001c006d0019c0049022b4001f0002c000700044000d0005c00710003400070001c0035000bc000b0004c069d000340007000f4010f00a84001100044001d0001c0007084d400890022c000d0001c00070007c001300254000b0013c00a30001c0007001b400e50003400650001c00070002c000d0034c01b10003400070001c000700044000d0013c000b0037c00070001c003b00164001f000d400070001c00070002c00c1000940013000440007002fc001700034006500e84000b0001c000d0018400290000000250001c00070001c00110002c00c10003400070001c00070046400c70005c00430031400070001c006100094001f) (extra := [87751])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row87751
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row93481 : Good 93481 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row94111 : Good 94111 :=
  row_sound (cs := [[2473, 1237], [37], [37], [1201], [37], [421]]) (by decide) (by decide +kernel)

theorem blk1_3032 : Span 1 3032 3160 := by
  apply block (n := 128) (bits := 0x1c0011000d400490030400070001c00070013c000b00034002b0004c00070001c000d0007c00430004400070001c002f00000000d0028c00a700304000700074024105234000b0009400bf0001c00110003400e5001b4003d0022400070002c0000001c40067000f400590001c000d0004c000d00044000b0001c0007001fc001d0007c0013003bc00070001c01250002c064900a04000d000bc00070001c54c500094004900074000b0001c00070007c00430011c006b0001c00070001c00610002c001700034001f0001c000700194003b00094002b000ac00070020c000d0007c000d0087400110001c00070003400130002c00250005c00070001c009500034001d0003401070001c000b00044023b002cc00590014c00070004c000d) (extra := [93481, 94111])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row93481
    · exact row94111
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row96001 : Good 96001 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row97231 : Good 97231 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk1_3160 : Span 1 3160 3288 := by
  apply block (n := 128) (bits := 0x7c00070022c00530031c000b0040400130001c002b00044001d00094000d0025400070002cfccd0019400610007c000d0001c00b5000d400350004c000b0001c00070001c00170003400290003400070001c00070002c000d0007402830010c000700044001300000000d006c4000b0001c000700094002b0005c002f0001c00070012400710002c00110007c01370001c00070011c013900434001d0019c00070001c000d000a400ad0030400170001c009d00224000d0002c0013004cc00070003400000025c00250039400070001c000b000340011000ac004f0007400070005c01390004c003b0002c00070001c00070046c0043005d400970003400070001c000b00184000d0045400650001c00130106c00170007c000d0002c0007) (extra := [96001, 97231])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row96001
    · exact row97231
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row100411 : Good 100411 :=
  row_sound (cs := [[41], [41], [97], [41], [97], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row100591 : Good 100591 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row102061 : Good 102061 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_3288 : Span 1 3288 3416 := by
  apply block (n := 128) (bits := 0x10c000b0004400070007c004300034002b000ac00070001c00070002c000000034001f001ac00070037c000d002cc001300224000b0001c000700494000d009a40025002b400070003400f10002c001f0004400070001c00070004c063d000bc00490005c0007000d4004f0014c005900274002b0001c0011000ec001f0002c7039000340007003ec00670000000e30039400070001c000b00000002500044000d0001c0007001c40061001b400ef0002c00290001c001d005bc04bd0003404bd0001c00070025c000b0005c00250020c00070001c006700dcc000d002fc00350002c00070001c00430004400c70009400070001c000700034000b0031400170029c00070004c00a300034003d000a400110001c000d05bb400590013c001d) (extra := [100411, 100591, 102061])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row100411
    · exact row100591
    · exact row102061
  · decide +kernel

theorem blk1_3416 : Span 1 3416 3544 := by
  apply block (n := 128) (bits := 0x7240049000a4003d00034000700074002b0002c00610014c00110001c0089000a400350004c000d0001c00070001c009d00124001d0030400070001c013900044002f0002c06f10001c00070005c001344954006b0011c001f0001c000b0025c000d004e400110001c00070001c0025000ac000d0002c00070001c010d00034001700034007f0001c000700044000b0007400970010c00070001c000d0007c003d0019400130002c0007000bc000d0004400110005c011b0001c0007000a4000b00094000d0001c00070001c06070004c001d000ac000d0001c0043002d4011500034001f0001c00070001c001d00184000b0003400470001c00130007c00110004421850001c00070002c008b0019c000d0007400250001c00290005c00a3) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row107251 : Good 107251 :=
  row_sound (cs := [[41], [41], [113], [41], [373], [41]]) (by decide) (by decide +kernel)

theorem blk1_3544 : Span 1 3544 3672 := by
  apply block (n := 128) (bits := 0x1c00170003400110002c006d000ac00070001c003d0003400130007c00070001c000b000bc000d00074014b0004400070001c000d0005c00590002c00070001c00250004c003d0007c000d0001c00070029c000b00044000d00184000d0001c001f003a400b50003400170002c00070001c00df0003400110003400530001c0007001ac000b001fc65710001c00070001c00fb00094000d0004c00070001c001100034021d0007c000d0007400070001c988100034000b0022c00070001c00070020c0013000440029000d400070002c000d003bc00470000000b30001c006500254000d001b4000b001c400070003402b30022c058f000bc00070001c00ad0002c01510005c000d0001c00070001c017500044001100034000b0001c0007) (extra := [107251])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row107251
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row110251 : Good 110251 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row110881 : Good 110881 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row112921 : Good 112921 :=
  row_sound (cs := [[61], [61], [277], [61], [89], [61]]) (by decide) (by decide +kernel)

theorem blk1_3672 : Span 1 3672 3800 := by
  apply block (n := 128) (bits := 0x2c001d0001c002f00404002b0004c00350001c00070011c000b00044000d0005c003d0001c00530010c009700184000d0002c0007001b4001300034001f0192400110001c0007004cc000b0003400000013c00070001c000d00824000d0043401190001c000700044001f000ac0025000bc00070003400290046c000b0012400070001c001d0005c007f0012400110016400070002c0067002b4013d0003400610001c0007003a4007f000f4000b0003400070004400470004c0017000ec00430001c00c10002c001f000ac000d0001c0007000a4004f0003400110007c000b0001c001300314000000034001d0005c00070001c001f0002c0035000d400070001c004f0010c000d0031c00710004c00070001c002500000000d001940007) (extra := [110251, 110881, 112921])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row110251
    · exact row110881
    · exact row112921
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row116101 : Good 116101 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row117361 : Good 117361 :=
  row_sound (cs := [[241], [73], [29], [241], [73], [29]]) (by decide) (by decide +kernel)

theorem blk1_3800 : Span 1 3800 3928 := by
  apply block (n := 128) (bits := 0x7c00130159400070001c00610013c000b00704001f0001c00070010c001d0016400000003400290001c00070004c00110030400ad000340007000940017000d4000b0018400070001c00c500544003b00b14000d0004400070002c004900074006d0012400070001c002b000ac035500034000b0019400070001c0011003c400000004c00070001c00070002c000d00274004f0001c00070001c02a5003ec001d00044000b0001c00070003400130003400430020c00070007c001d0002c004f0022c00070001c000d000ac009d0019c001f000ec00070004c000d004e400290007400070001c00590003400130002c000d0001c0007004cc00ef0022c001f00124000d0001c000b003940017002d400e30034c00070043c00a70019c0061) (extra := [116101, 117361])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row116101
    · exact row117361
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row120511 : Good 120511 :=
  row_sound (cs := [[181], [37], [37], [101], [37], [113]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row120691 : Good 120691 :=
  row_sound (cs := [[61], [61], [11689, 5], [61], [353], [61]]) (by decide) (by decide +kernel)

theorem blk1_3928 : Span 1 3928 4056 := by
  apply block (n := 128) (bits := 0x3bc000d000ac000b0003400070001c0007004f4000d0043c00610001c00070002c00130066400170046400070001c00070003400490007c000b0001c00070001c010d0004400d30000000070001c000d0002c00950000000d30005c00070001c00250007c003b000ac000b0001c0007000d400290138400130007400070001c01150002c000d0028c000d0001c00170004400110003400b50001c00070001c002f0004c004300034008b0001c00830544400650002c00110001c00070001c06cd0005c000d000f4002b0001c000b00034004913ea4000d00124000700044004900034008b0002c00350001c00a30007c00530003400170004c000700074000b00224001100044001f0001c000700094006b0138400b30002c000700034003d) (extra := [120511, 120691])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row120511
    · exact row120691
  · decide +kernel

theorem blk1_4056 : Span 1 4056 4184 := by
  apply block (n := 128) (bits := 0x10c0007000ac005900044001100274000d0001c00070002c002f0003401b1002d4000700254001f00724003500034000b0001c0025004e4004f004dc00290007c00070005c00430002c000d007cc006b0001c001d000340011000f401390001c00070001c002b0003400a70004c00070001c00710096400170002c003b000440007000bc000d00094000d00fd400070001c000b000740013000a400530028c00070003400110020c00fb0002c00c70001c000700034006d00094018d0001c00070004c000b000ac01070004400070001c0007000f4001d0003400250002c00070056c0097002fc000d0013c00130001c00110019c000b0011c000d0001c0007000ec00a30003400df0018400070001c001f0005c015d0003400350001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk1_4184 : Span 1 4184 4312 := by
  apply block (n := 128) (bits := 0x46c001f00404000700274000d0002c000d0029c00070001c00070007c000d0004401670043400070003401150005c00b30037c00c50001c004700034008b0002c000d0001c00070007c00c7001b400a30045400070001c000b0009400350016400130003400070001c001100044001d0002c00e30001c008b0013c0097001ac000d0001c000700124000b0004c001f0019c00110001c000700034011b0003400830002c00070013c000d0034c00250007400070001c001300044000b0034c026b0001c00070001c001700074000d000bc00070001c00070003400430018400110004c00070001c00b500034000b00614001d0001c000d0615400250005c01190009400070002c000d019e400130003401510001c0007000ec001f000a4000b) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row132331 : Good 132331 :=
  row_sound (cs := [[4657, 17], [37], [37], [4657, 17], [37], [113]]) (by decide) (by decide +kernel)

theorem blk1_4312 : Span 1 4312 4440 := by
  apply block (n := 128) (bits := 0x4c00d30002c000d0001c0007000440061004cc015b0005c00470001c000b00034020b0003400250001c000700094000d0004400110002c00070001c000700000000d00574000d0007400070001c000b0007c00290004c00070001c000700034002b0013c003d0002c00070001c001d000344541000f400070001c000d0005c000b004cc00650001c00070001c00350013c010f001fc001f0001c00070030400ad00094000d0004400070004c006b000a4000b003ec000d0001c0007000f4002b000ac00890001c00070002c00110003400f10003400130001c00070007c000d003c4000b0005c00070001c009d000f4000d0004400070001c00070002c00e90004c0049000d400070001c001d0003401190010c000b0001c0011000bc0745) (extra := [132331])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row132331
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row136951 : Good 136951 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk1_4440 : Span 1 4440 4568 := by
  apply block (n := 128) (bits := 0x1c000d00000010d005bc008b004940007003a4000b0028c00670003400070001c00110003400610010c002f0002c00070001c001700124000d000ec000d0001c006d000a4000b000440013003bc0007002d400250014c00710003400070001c000700074000d0005c03ad0001c00070001c003d0004c000b000a400df0001c00070003400250007c000d0001c00070002c008300034007f0011c00170001c0013001b4001d00094000b0001c000700224000d0038c007f0031400110001c002b0002c000d0018400250004c000700034004f00124006d001c4000b0001c013700044001100074009d002fc00070001c000d0002c00130003400250001c002f0019c00170010c00110003400070016400530007c000d000a400070001c0007) (extra := [136951])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row136951
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row137491 : Good 137491 :=
  row_sound (cs := [[1061], [181], [29], [601], [617], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row138841 : Good 138841 :=
  row_sound (cs := [[241], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row140521 : Good 140521 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk1_4568 : Span 1 4568 4696 := by
  apply block (n := 128) (bits := 0x14c00350001c000700034000b000a400110001c00070001c0000000340017004f400070001c00250030400c70022c0ffd0001c000700044000d005d4000b0004c00070001c00070025c000d00bbc00290005c00070002c04ff0059c0011000ac00430001c00070034c0013001b4000b0052c00070001c002f00094001f00074003d0001c00170002c02d70020c004f0003400070004c0000001fc008900164000b0001c000700274001100124000d0001c00070001c00950002c0053000ac00130001c0007000a400df00034002500044000700184003b00464001d0003400ad0001c011b00074000d0002c00170007c0007003c400110010c00710000000650001c000b00034001f000f4006b0001c00070001c00130003400470002c002b) (extra := [137491, 138841, 140521])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row137491
    · exact row138841
    · exact row140521
  · decide +kernel

theorem blk1_4696 : Span 1 4696 4824 := by
  apply block (n := 128) (bits := 0x404000b000f400170001c00070007c005900034008b0003400070002c007100af4000d00044001f0001c00a700164000d005bc000b0001c00070005c00670018415c100d6c00e90001c00110002c017b0003400430001c0007000ac000d0004c03c7004dc000b0001c00070007c000d0004400ef000a40007002b401390002c000d0028c00830001c001300034003d00124015d0001c000700074007f0003400250005c00070001c000d000d4067f0002c001f0004c00070001c002b00044013300034002f0001c000b0007c02590013c00290001c00070001c001d0039400130002c000d0001c00070010c003b00034015d0009400070007c000b0013c00490003400070001c000700044000d0031c001f0002c0007000f4006100074000d) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row146161 : Good 146161 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row147031 : Good 147031 :=
  row_sound (cs := [[41], [41], [61], [41], [61], [41]]) (by decide) (by decide +kernel)

theorem blk1_4824 : Span 1 4824 4952 := by
  apply block (n := 128) (bits := 0x1c001f00224004f0082c00070001c00530002c00ad0038c00250001c00070009401750005c00250004c000b0001c000d0007400a30022c00110011c0007001c4000d0002c00430007c00070001c000700b740013000ac00170001c0007000440049000d400350004c000d0001c00c700000001d0002c0301001ac00070004c0029002d400110003400070001c000b0043c000d0019400430041c0007001fc011900314000d0002c00130001c00070003400000007400c1000ac00070001c000b0003401510009400070001c00d30004400110004c02e30002c0007000a4000d01b34000d0013c00070001c0007002fc000b0005c001d0004400070003400130007c003b0012400070001c000700034002f0045400f1002cc00070001c0011) (extra := [146161, 147031])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row146161
    · exact row147031
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row151141 : Good 151141 :=
  row_sound (cs := [[61], [61], [113], [61], [157], [61]]) (by decide) (by decide +kernel)

theorem blk1_4952 : Span 1 4952 5080 := by
  apply block (n := 128) (bits := 0x4400070001c00c50002c001d00034003b0001c0059003c4000d0011c0013000bc000700304001100254000d005bc00290001c000700034001f0002c000d0001c00070001c00250003400a30004401850001c000b000ac002b0003400000022400070001c000d00074000d0002c00070001c00110005c0083003a4574d0007c000700034000b00034002f000a4001d0001c0167000ec003500044000d0002c00070001c00b3000a400170003400070001c0007000ac000b000ac00470003400070001c001f04e4400130018400970001c0065003040049010fc000d0005c00070001c004900044000b0007400250001c00070004c001d0003400670001c00070002c000d009a4009d0007c00110001c00170b834000d000ac000b0022c0007) (extra := [151141])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row151141
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row154501 : Good 154501 :=
  row_sound (cs := [[2887, 19], [2887, 19], [29], [101], [397], [29]]) (by decide) (by decide +kernel)

theorem blk1_5080 : Span 1 5080 5208 := by
  apply block (n := 128) (bits := 0x2c002f0001c000700034063d0054400490004c00110001c000b00034003d0014c006d0001c00070001c0017000f40ab50002c00070001c000700044001300034001f0003400070001c000b00074000d000d4002b0001c00e3005ec000d0005c000d0002c00070004c011b00094010f0020c00070001c000700034000b000340000001c4000700044010700cac001d0003400130001c00290025c000d00094001f001fc00070001c001d000ec000b0043c00070001c003d00034015b0004c00250010c00070002c003500034001f002b400070001c000d001ac00532f674000b0057400070001c001300074010d0031c00070001c00070002c0011004cc000d0001c00070028c013700454002500194000b0001c002b001b40025004e40101) (extra := [154501])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row154501
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row158161 : Good 158161 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row158791 : Good 158791 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk1_5208 : Span 1 5208 5336 := by
  apply block (n := 128) (bits := 0x7400110003400130001c00070001c000b0031c0017001ac00070001c00431a624000d001c4000d0002c0007004f412790004c000d0022400f10001c003b00034000b0029c00290005c0007001b40011000ac002b005bc00070001c000d00000000d0007c00970019400070001c000d00094000b0004400d30001c00170003407090007400530004c00070002c00000007c002500274000d0001c001100044004f000a4000b0001c00070001c00e90005c00130003400a30001c00070002c00ef00044001d0001c00070001c004f0019c000d000f4000b0001c00070004c0025001b400170009400070022c00250002c2719002fc00070001c0035000d4002900034001f0007400070001c000d00044002b000ac00070001c00950007c000d) (extra := [158161, 158791])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row158161
    · exact row158791
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row160861 : Good 160861 :=
  row_sound (cs := [[101], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row163321 : Good 163321 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row163771 : Good 163771 :=
  row_sound (cs := [[15461, 3], [15461, 3], [29], [101], [881], [29]]) (by decide) (by decide +kernel)

theorem blk1_5336 : Span 1 5336 5464 := by
  apply block (n := 128) (bits := 0x1c0007002b4000b00000000d0007c000700094001100044002500074000d0001c008900b5c00130003400000046c00070005c012500034000b0003400110001c000700614006b000f400950043c00070002c001f0010c000d00544001d0001c00070004400170028c000b0001c00070001c00e500034006d0041c00130001c009d0002c00df000340011004dc00070001c000d002d4008b0005c000b0001c00070195400650004c06d90001c000700034001f0002c04450009400670001c000700184001d001c4011b0059c0007004340013000440011000ec00070001c001d003ec00000002c01910003400070001c006500394000d0007c01330001c000b0005c000d000bc000d000a400070013c002b0003401e70002c00070001c0007) (extra := [160861, 163321, 163771])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row160861
    · exact row163321
    · exact row163771
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row163981 : Good 163981 :=
  row_sound (cs := [[], [73], [29], [601], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row164011 : Good 164011 :=
  row_sound (cs := [[61], [61], [97], [61], [97], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row164191 : Good 164191 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row164371 : Good 164371 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row164881 : Good 164881 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row167311 : Good 167311 :=
  row_sound (cs := [[601], [601], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row167611 : Good 167611 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_5464 : Span 1 5464 5592 := by
  apply block (n := 128) (bits := 0xa400430001c000700000006700224001d0001c00070002c000d0004c00b50000001990001c0007016fc001100184000b0001c00070003400250012400470027400070001c00130002c002b000ac0017000440007000f40067003c4001f00034000b0001c017b001c4003b002cc0035000340007001ac00110002c000d000bc00070001c0007000f4001f00094000d0001c00070014d21b10010c00130004400070001c00070019c007f0002c002b0001c00070001c00170007400950003400070001c000b0004c000d0013c000d0031c00070001c000000584000d0002c00250001c000700034001f000440011000ec00070019c000b00034001d0000000070001c000d002d400610000000a70002c00070001c00290000000000004c0017) (extra := [163981, 164011, 164191, 164371, 164881, 167311, 167611])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row163981
    · exact row164011
    · exact row164191
    · exact row164371
    · exact row164881
    · exact row167311
    · exact row167611
  · decide +kernel

theorem blk1_5592 : Span 1 5592 5720 := by
  apply block (n := 128) (bits := 0x184000d0005c00070001c00250002c001300124000d0001c0007004e400470007c00d310a24000b0001c010f0003400c70003400d30001c00070004c000d0002c01390019c00070001c002b0007c000d0007401750020c00070001c01cf00094002f000f400110001c0107000340d810002c00610031400070001c016f00034003b000a401150001c000b0004400b50004c001d0001c00070001c000d00e2c00170002c006b0001c00070007c00c10039400110029c00070001c000b0011c00ad00e5c000d0001c0007000bc006d0037c00430002c00070004400e3000f400670003400070001c00070025c000b00074001f0001c0007002fc0053000f4000d0004400590001c0017001c4002b000ac00130001c0007000d4010100034000b) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row172351 : Good 172351 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row173671 : Good 173671 :=
  row_sound (cs := [[41], [41], [29], [41], [181], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row174061 : Good 174061 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row174721 : Good 174721 :=
  row_sound (cs := [[41], [41], [241], [41], [241], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row174901 : Good 174901 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_5720 : Span 1 5720 5848 := by
  apply block (n := 128) (bits := 0x1c006d0002c0011009ac00070001c000d000ec000d000a4003d0030400070001c001710c9400000007c001d0001c00130009400000002c01850001c00070001c015b000bc002b000ac000d0001c000b0004400110005c02590004c000700574003d001b400000002c00bf0001c001f000f400290039400650004400070010c000b00000000d0022c00170001c004900034005900124003b0002c00070011c0011000340053000ac002b0001c001d0004c000b0007c00970018400070005c000d0064400430004400070001c0007000a40035001ac00ad0009400070003400250007c000b0000000070001c00110007400171a384004f001b400070002c000d0049401670004c018d0001c00ef012f4011b00044000b000340007000ec009d) (extra := [172351, 173671, 174061, 174721, 174901])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row172351
    · exact row173671
    · exact row174061
    · exact row174721
    · exact row174901
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row176191 : Good 176191 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row176551 : Good 176551 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row176641 : Good 176641 :=
  row_sound (cs := [[541], [73], [29], [101], [73], [29]]) (by decide) (by decide +kernel)

theorem blk1_5848 : Span 1 5848 5976 := by
  apply block (n := 128) (bits := 0x13c000700074000d0043c000d0052c00070001c000b00034001f00044017f0001c00070004c002f0003400430002c00070001c00070028c00c1004f4065b0005c00070001c000b0020c001f000f400130001c00070045400250041c00610002c000700034004900044001100124008b0001c001700034000b0004c0115000a400070001c004f000740025000d400110001c00070043401a50034c00a30003400070001c00130005c000b00094003b0001c004f000440097008ec000d0007c00070002c000000034001d0000000070001c000700034001f00034000b00274000700544000d00000028d0016400e50001c00070002c000d003ec00130001c000700044001f00224002b00074000b0001c00070003401a30040400df0038c0007) (extra := [176191, 176551, 176641])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row176191
    · exact row176551
    · exact row176641
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row183091 : Good 183091 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_5976 : Span 1 5976 6104 := by
  apply block (n := 128) (bits := 0x3d0019c000700044000b0019400c70003400070001c00130059c004300074001f0002c00070005c0025000a400110009400b30001c00070007c000b000ec000d0004c00070001c03550028c00970019c00070001c006d00034001700034001d0010c00070001c0061005d4000b001c4002f0001c000700164000d00094001f0025c00070002c0029000f4000d0005c00070001c000700034009d003c4000b0004400070001c00c100034012500904007f0001c000d0002c0139000d400b50001c00070007c00110009463c500034000b0001c0007000940049000bc0119001240007000a400490002c006700044000d0001c00070005c0043002fc00470001c0007000ac002b00664001f0003400070001c0011002d400130002c0025) (extra := [183091])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row183091
  · decide +kernel

theorem blk1_6104 : Span 1 6104 6232 := by
  apply block (n := 128) (bits := 0xd4000b00094000d0016400070004c003d0005c00490030400070001c001100034006d0003401150001c000700614002500034000b0133400130001c000d0011c002b0004400170001c00070002c0097000940029000bc01af0001c00e90014c001d0004c000b0001c00070001c00bf001ac000d000d4000d0001c001d0002c00e5001b401510001c00070001c001300044007100034000b0001c01910009400b5000ac00250001c00070001c00170002c000d001fc00110001c000700074002f007cc000d0001c00070001c00a7000340059001fc00070001c003b0004400470002c00130001c000700634000d000d400290031c00070001c000b0007c001d000ac00110001c00070003400290004c00710002c00170001c0053000340095) (extra := [])
  · simp
  · decide +kernel

theorem blk1_6232 : Span 1 6232 6360 := by
  apply block (n := 128) (bits := 0x1c001302ee4001f0014c00110001c00070002c001d0004c009d00034003d0001c000700094000d002d4000b0004c0007000440083006c4000d004e400070001c00070002c00e50010c00ad0007c00070001c006100034001100494000b0001c00590005c001f000340649000ec00070001c000d0002c00250007c017b0001c00070004c014b0019400490001c000700034001f016fc00170013c00070001c0029000bc00110002c00350001c00070001c020b001c4007f0003400070001c000b004cc00530068c00890003400070001c013d009dc000d0002c00070001c0043002cc00c5354d4000d0001c000700254000b00034006101b7c00070001c0017000ac001300034010f0002c00070001c000d23ee4001100044001d0001c001f) (extra := [])
  · simp
  · decide +kernel

theorem blk1_6360 : Span 1 6360 6488 := by
  apply block (n := 128) (bits := 0x11c00070001c00070002c008b000a4001f0001c0007000340017000bc00a700044000b0001c000700034003d0020c001d0001c00070001c026b0002c002b0003400070001c00110031400250004c00290003400070007c007100434000d003bc00610001c00070012400a30002c000d0007400070001c001300034002500cdc00170001c000b0003402e30003401b7003a400070001c000d00184001f0002c00470001c00c1408f4000d000a400670001c00070005c000b00044000d0039400950001c006500034016f009dc00130002c00070001c0071001b40035005ec00110001c000d000f4000b000940029000bc000700074000d0004c001f000ac002b0001c00070004400290022c0049003ec000700404033d0010c000b0005c000d) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row197161 : Good 197161 :=
  row_sound (cs := [[41], [41], [29], [41], [73], [29]]) (by decide) (by decide +kernel)

theorem blk1_6488 : Span 1 6488 6616 := by
  apply block (n := 128) (bits := 0x2c00170018401250001c000700044001100034003b0004c00070001c0025000d401850003400830001c01b10010c000d0002c00110005c0007000ac002b0012400130030400070001c000b000340133000344f850001c00070004404690007c00000002c00070001c000d0004c01190009400bf0064400070001c000b0010c00110039400070001c016100074039700254000d0002c0007000ec002b0005c0089001b4000d0001c000700614000b00034003d0001c00070001c007f0007c00e30003400250001c00070009400110004400170014c00070037c007f00124000b003c400490001c015b0007c001300544000d0004400070002c002b00034006b00194006d0001c00970010c003500074000b000a400070004c000d00044003b) (extra := [197161])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row197161
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row199021 : Good 199021 :=
  row_sound (cs := [[601], [37], [37], [101], [37], [449]]) (by decide) (by decide +kernel)

theorem blk1_6616 : Span 1 6616 6744 := by
  apply block (n := 128) (bits := 0x1c00df00c4c481d000a400130001c000b00184008b00124000d001c400070005c001100074000d0002c000d0001c00070028c01c10004c002b0001c00070001c000b00094003d00034002f0001c0035008ec0017000f401990002c00070001c001300a0c000d0007c00070001c00110031c000b0097c01a30001c00070014c004f0003400ef0005c00070001c0007000940011000440025000ac00070001c000d0004c000b0007400070001c001f000ec000d000bc00130001c00070002c003d000a400e9000d400070001c00c5000f400670025c000b0001c0007004dc003d0004400250029c001d0001c00610002c00250007c00000003400070052c01330011c000d0013c000b0001c0013006bc01010022c000d0001c0007002cc0029) (extra := [199021])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row199021
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row203461 : Good 203461 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row205201 : Good 205201 :=
  row_sound (cs := [[24001, 11], [181], [29], [3701, 3], [24001, 11], [29]]) (by decide) (by decide +kernel)

theorem blk1_6744 : Span 1 6744 6872 := by
  apply block (n := 128) (bits := 0x4c0007003ec000b0003400350031c00110001c00290009400830056c011b0002c00070001c000d0014c0013000bc00590001c000700044000b002b400170007400070003400000028c0065004cc00070001c003d0004c00610004400110001c0007001b4061f090a4000b001ac00670001c0007002740089000340dfd0003400070002c001100404000d0059c00a70001c0049000ac002b00664000b005d400070001c00170003400110004c00070001c00070002c001f00034006700094000700074010f000ec000000034000b0001c00070025c000d0005c000d000f400070011c00530002c01150034c00070001c0007000340011000ac008b0007c00070004c001d002fc00490009400170001c000d003c4001f0002c0011000440007) (extra := [203461, 205201])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row203461
    · exact row205201
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row207301 : Good 207301 :=
  row_sound (cs := [[41], [41], [73], [41], [73], [41]]) (by decide) (by decide +kernel)

theorem blk1_6872 : Span 1 6872 7000 := by
  apply block (n := 128) (bits := 0x3400950003400070001c006700304002f0020c00070001c001d0041c000d0004c000d0004400070001c006100034000b000ac001f0001c0007000d400250003400d30001c00070002c00110037c019100034014b0001c003b0005c000d001c4000b0022400070001c00490025c000d0004400070001c00bf0002c00290013c01390001c000700164002500034001700094000b0001c000d0052c001d0018400130001c00070019c000d0002c04270063400350001c000700034001100044001f0005c00070001c00000004c000d00584000d0001c0007000a4003d0002c013d0022c00070001c01bb000f4001f0003400c70001c000b003a4000d004cc01510001c00070007c004900044000d0002c00070001c00070003400290022c001d) (extra := [207301])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row207301
  · decide +kernel

theorem blk1_7000 : Span 1 7000 7128 := by
  apply block (n := 128) (bits := 0x3400470025c79390018400070002c00170004400130016400070001c000d00664000d005fc000b0068c000700194000d000ac001d0003400110001c001f0002c00490005c000d0001c00070001c00890031c00e50007c000b0001c002f0004401cd0009401fd0013c0007000d4003b0002c04930003400170001c00070004c00710007c0011000a40007002d40043000ac000d0004c00070001c000700034003d0002c01af0072400070004400110003470f90028c001d0001c000b00094001300034007f000bc0007001ac000d008ec00110002c00070001c0007006c400170007c002900124000700034000b015dc002b000ac00ad0001c000700394002900bd400250002c000700094000d0007c00650005c00130001c004f00184000b) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row214021 : Good 214021 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_7128 : Span 1 7128 7256 := by
  apply block (n := 128) (bits := 0x1c010d0002c000d0004c01070007400070001c00b500184000d00314000b0001c00070013c001101354000d0005c00070001c00130002c00970022400070001c000700254001f0054400110004400070001c000d004f4000d0159400070001c00170038c00a30002c00650001c00070003400110022c002900574003d0001c000b0011c003b0018400130007c00070007400290005c00df0002c00c10001c0007001c4001f0034c002f0003400070022c000b0004c01750007c00070001c0011007040167001fc000d0002c00070001c001d00034004f0057400070001c001300b74000b0003400110001c0007000a4002b00254003d00034006b0001c00a70046c000d000f4000d0004c00070001c000000074000b0007c00070001c0119) (extra := [214021])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row214021
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row218371 : Good 218371 :=
  row_sound (cs := [[41], [41], [277], [41], [277], [41]]) (by decide) (by decide +kernel)

theorem blk1_7256 : Span 1 7256 7384 := by
  apply block (n := 128) (bits := 0xf400070001c00070007c01850013c00250001c00070005c006d003ec016f00034002f0001c00890004c00ad0002c002b0003400070001c006b00044000d003a400290001c000b0014c001706814000d0001c00070001c00350003400250002c00110001c00070019c001d000340af1002cc00070001c000b000f400bf0004c010f0001c000700044000d000bc002b0002c00070007c008b000f4003b000a400070001c000700034000b0007400110009400070001c01b700034003d0771400070001c000d00164007f0052c0061000d4000700044000d0b864000b002d400070001c00070005c007f00000001d000ac00070002c002f00044001100094000d0001c0025004dc001f0010c000b001b40007000f401610013c0017000340007) (extra := [218371])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row218371
  · decide +kernel

theorem blk1_7384 : Span 1 7384 7512 := by
  apply block (n := 128) (bits := 0x5c0011000bc00070001c000b000f4000d0007c0043004cc0007005bc00130010c000d0002c017f0001c002b0003400250031c00170001c0007006bc000b0003400ad0007400070001c000d000a400110004400670002c00070001c000d00074002500a5400430001c000700124000b0007c00130004400070001c00250022c025900094000d0001c0035000ac002b00274021d0025400070001c00110004c000b0003400e30001c00290010c005336c74003b0001c00070002c000d002d4000d00044011b0001c0013001fc009d0005c000b0001c0007000bc00610003403a90037c001f0001c00110002c002b0003400970004c0007003bc000d0010c00e5000d4000b0001c001d0040400d30004400490001c00070003434a50002c0013) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row226381 : Good 226381 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row228451 : Good 228451 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk1_7512 : Span 1 7512 7640 := by
  apply block (n := 128) (bits := 0x1c000b003140043001c4000d0001c00070004c001100044016f0002c00070001c014b0011c00fb0003400070001c01c12fd74000b00000004f0058400070001c000d000d4000d0007c00070001c009d0005c013900094002900454000700074001f00034000b0004c01a50001c006d070f400e9000340025004e400070002c000d0028c0017000ac00110001c00070013c0013000f4000b0001c000700034001d00094003d0007c00250001c00590002c0151000a4000d0005c00070004c001f0056c004700034000b0001c007f005d400000073400110003400070001c00df0002c000d002b400130001c00170010c009700f94000d0001c000700044017b0003400250043400710001c0007002fc00290002c01cf0020c00070041c00b3) (extra := [226381, 228451])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row226381
    · exact row228451
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row230311 : Good 230311 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row231571 : Good 231571 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row231631 : Good 231631 :=
  row_sound (cs := [[461], [461], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

theorem blk1_7640 : Span 1 7640 7768 := by
  apply block (n := 128) (bits := 0x614000700044000d0037c001f0027400070001c000700634000d0012400130001c000700034002b00094000b00a0c00070001c002f00254001d0005c00590001c00070002c000d005ec00430022c00070001c00070025c00df000ec000b000340007000a400b500000001f0000000170001c00070002c001100074000d0001c00070001c002b0004c009700184000b0001c00e501b64001f0003400430004400070005c00470002c0071002cc01190001c001300304000d00124001d0014c00070001c0011001ac000d0000000070001c00070003400170002c00290004c00070010c003d0038c002b0004400350001c000b009dc001f004f4006d0007400070001c000d0016400130002c01df0001c001100034031d0029c000d000a40007) (extra := [230311, 231571, 231631])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row230311
    · exact row231571
    · exact row231631
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row233341 : Good 233341 :=
  row_sound (cs := [[461], [37], [37], [461], [37], [461]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row234571 : Good 234571 :=
  row_sound (cs := [[61], [61], [29], [61], [433], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row235621 : Good 235621 :=
  row_sound (cs := [[1201], [37], [37], [101], [37], [281]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row236701 : Good 236701 :=
  row_sound (cs := [[41], [41], [29], [41], [61], [29]]) (by decide) (by decide +kernel)

theorem blk1_7768 : Span 1 7768 7896 := by
  apply block (n := 128) (bits := 0x6c4000d001ac00070002c0000004dc02dd0007401670001c0011002b4002500034000b0005c0007005fc01150007c0035003ec008b0001c00b30002c000d00044016f0001c00070001c00a3001c400250004c000b0001c0017000340000000340067004f400070014c00610002c0029000ec001f0001c000d0007400130043c002f0001c00070001c00c50004400430012401d30001c00490018400250002c000d0009400070004c017b000000067000f4000d0001c000b0007c004f0003400170001c00070001c00d3000a400710002c00130001c001d00044000d01204025f0001c0007000ac000b000bc000d002d400070001c00250003401250004c00110002c00070001c00000003401070079c00070001c000700074000b000340035) (extra := [233341, 234571, 235621, 236701])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row233341
    · exact row234571
    · exact row235621
    · exact row236701
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row237331 : Good 237331 :=
  row_sound (cs := [[181], [37], [37], [181], [37], [181]]) (by decide) (by decide +kernel)

theorem blk1_7896 : Span 1 7896 8024 := by
  apply block (n := 128) (bits := 0x2c003b0018400110001c00070005c00650014c006d00694000b0001c0029000ac00250016401cd0001c00070004400430002c006b0007c000d0001c0061005bc0017000f400130001c00070001c001f0003400110003400070001c0007000a400350002c00470029c00070001c001d0004c000d0005c00b50001c000b007240161000ac000d000ec0007003c4006d0003400c10002c00070001c001300044001100034004f0001c00070068c000b000740337001fc00070001c0007000f4000d0007c00110002c000700034002f00394004f001fc00290001c00070005c000b000ac002b0001c00070001c0011001b400130019400890001c000700000003d0003400830003400070001c003b002d4000b00044015b0001c01390004c000d) (extra := [237331])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row237331
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row240811 : Good 240811 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row241291 : Good 241291 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row241861 : Good 241861 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row241921 : Good 241921 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row244261 : Good 244261 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk1_8024 : Span 1 8024 8152 := by
  apply block (n := 128) (bits := 0x1c008b00034001d001b4000d0001c00070001c000000034003b0004400070001c0043001b4001f0002c00170001c00070001c000d0077c000d0004c00fb0001c000b00044002f0007400ef00194000700034017b0031c018d0002c00070001c004f001ac001300044016f0001c00070001c000b0012400530003400590001c002b00184001f00034001d0002c00070004c001700094000d0016400250001c00df00094000b00494000d002740007000bc001f00044007f0010c00130001c0007004cc00000003400000007400070001c006701904000b0003400110001c0007000a4000d0004c00250012400070002c004900000000d0025400170001c00070003401eb00034000b000d400070031400130013c01a500000002f0001c000d) (extra := [240811, 241291, 241861, 241921, 244261])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row240811
    · exact row241291
    · exact row241861
    · exact row241921
    · exact row244261
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row247531 : Good 247531 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row248161 : Good 248161 :=
  row_sound (cs := [[4241, 3], [37], [29], [601], [37], [29]]) (by decide) (by decide +kernel)

theorem blk1_8152 : Span 1 8152 8280 := by
  apply block (n := 128) (bits := 0x34001f0001c000b0004400590046c00000003400070001c002900094002b0002c001d0001c0047000bc017f00274000d0001c00070001c000b0003401190000000070001c015d0005c004f00034006d0002c000700044000d0004c47b1000f400d30001c0151005bc000b0079c0025002b400070001d5ccd006ec0011000ac00070001c001300034006500034001f000a400070001c0259004e4000b0037c00070001c000d0007c011b0010c00f10004c00070002c000d001fc001f0019c00070001c00350011c001100044000b0013c00070007c0065001fc00130014c000d0001c00170002c003d0003400290004400070001c0083000f4013d00034000b0001c01010004c000d0019c00e50025c00070001c00110002c000d004540007) (extra := [247531, 248161])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row247531
    · exact row248161
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row248821 : Good 248821 :=
  row_sound (cs := [[41], [41], [97], [41], [97], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row250051 : Good 250051 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk1_8280 : Span 1 8280 8337 := by
  apply block (n := 57) (bits := 0xd0000000130001c00b50002c010d0007c01b10001c000700224007f00034001d001ac000b0001c0007000ec00170004c00e5001c400070029c000d0002c002f0009400070001c00250037c01070020c01f30001c00070003400130003400000005c00110001c00070022c03e50002c014b0031c0007002fc000d006945179) (extra := [248821, 250051])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row248821
    · exact row250051
  · decide +kernel

theorem span1 : Span 1 88 8337 :=
  (join (join (join (join (join (join blk1_88 blk1_216) (join blk1_344 blk1_472)) (join (join blk1_600 blk1_728) (join blk1_856 blk1_984))) (join (join (join blk1_1112 blk1_1240) (join blk1_1368 blk1_1496)) (join (join blk1_1624 blk1_1752) (join blk1_1880 blk1_2008)))) (join (join (join (join blk1_2136 blk1_2264) (join blk1_2392 blk1_2520)) (join (join blk1_2648 blk1_2776) (join blk1_2904 blk1_3032))) (join (join (join blk1_3160 blk1_3288) (join blk1_3416 blk1_3544)) (join (join blk1_3672 blk1_3800) (join blk1_3928 blk1_4056))))) (join (join (join (join (join blk1_4184 blk1_4312) (join blk1_4440 blk1_4568)) (join (join blk1_4696 blk1_4824) (join blk1_4952 blk1_5080))) (join (join (join blk1_5208 blk1_5336) (join blk1_5464 blk1_5592)) (join (join blk1_5720 blk1_5848) (join blk1_5976 blk1_6104)))) (join (join (join (join blk1_6232 blk1_6360) (join blk1_6488 blk1_6616)) (join (join blk1_6744 blk1_6872) (join blk1_7000 blk1_7128))) (join (join (join blk1_7256 blk1_7384) (join blk1_7512 blk1_7640)) (join (join blk1_7768 blk1_7896) (join blk1_8024 (join blk1_8152 blk1_8280)))))))

theorem blk7_88 : Span 7 88 216 := by
  apply block (n := 128) (bits := 0x2c00050007c004f0001c00070001c000d000140017000bc000b0001c000700574002b000ac0013000f400070001c036d0002c004900014000d0001c0007000a400250003400b50005c00070001c00050004c00050003400110001c00070007c000d0002c00050001c000700074000500014000d000ec001f0001c000b00044002f000d4002b0001c00070001c00250003400050002c00070001c0029001fc00050003400110004c00070001c000b0005c003d0027400070001c00070007c000d000f400050002c00070003400050001400130001400070001c000700034000b000940017000ac0007000bc011b0007400110003400070001c00350004c01b100574001f0003400070001c000500dcc000b0013c00070001c00070007c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk7_216 : Span 7 216 344 := by
  apply block (n := 128) (bits := 0x1c000700074003b0001400490010c00070016400250003400050004c00070001c002b000ac003d0002c00470001c00070005c000d000f400050007c00350001c000b0001400110028c00290001c000700034001f0019c00f10002c00070001c0007000bc00170009400050004400070004c000b0013c00f10003400070001c001f000ac00130007404b10002c00070001c001100014000d0005c00130001c00070013c000b000a4000d0001c0007001240005000d400490004400250001c003d00094000500034001d0011c00070001c000d005ec000b0003400530001c0011000ac000d000ac00050001c00070002c00130007c000d0054400070001c000700034002900044000b00074000700094003b0003400250001400070001c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_344 : Span 7 344 472 := by
  apply block (n := 128) (bits := 0x10c00070001c000b001ac004700044001300034000700194021d0005c003b0002c00070001c000700014001f0022c000d0001c00070001c000b0004c00050019c00070001c002f0052c00050003400170002c0007000a4000d00044001f0013c001d0001c001300014000b0001400350001c00070001c035b001b4000d000ac00110001c005300034001f0013c00250004c00070001c004300034000b0001400070001c000d0004400050011c0005000bc00070002c0017000140013000f400070001c000700014075100014000b0007c00070001c0005007cc0067000f4000d0001c001d0002c001f0005c00610001c000700044025900014006500034000b0001c000700014000d000140005000a400070001c001f0002c000d000140017) (extra := [])
  · simp
  · decide +kernel

theorem blk7_472 : Span 7 472 600 := by
  apply block (n := 128) (bits := 0x1400830004c001f0001c000700034006d0090400250002c00070013c002b0018400110001400070001c000d00014000b00014003b0001c000700074000d00014003d0010c00070001c00070007c0005000f40065001c400070004c000500124000b00014000d0001c00070005c00110003405290001c00070002c001d000ac002b0003400130001c00430011c000d006c4000b0004400070001c000500014000d0001400070001c00070002c00250004c000d000940007000ec001100034001f00164000b0001c0007000f4004f0003403c70005c00070007c000d0002c002b0004400070001c00070014c000d0037c001f0001c0007000340061000bc001d0009400490001c00110003400050002c03a90019c0007000d4002900014001f) (extra := [])
  · simp
  · decide +kernel

theorem blk7_600 : Span 7 600 728 := by
  apply block (n := 128) (bits := 0x1c00050013c000500034002f0001c001100014001d0019c002b000ac00070001c00170004c000b0007c00070001c000700034002500044000d001b400070002c000500034000500014003b0001c00130016400d30005c000b000d40007000f4000d0019c0061001ac00070001c00070002c000d000bc00710004c000700034002500044000500094000b0001c00070019400970014c001d0001c00070001c00c70002c00130003400110001c00070019c00050007c004f0003400070005c008b0010c000d001fc00290001c00070004400350002c000d000740007000ac002f0007c0005001fc003d0001c000b0001400170003400110001c00070001c000d0001400050002c00070001c00470007c000d0010c00050001c000700044000b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_728 : Span 7 728 856 := by
  apply block (n := 128) (bits := 0x1c00070002c00250018400170012400070001c0035000340013000a4000b0001c00070004400050010c06cd00034001d0001c00070002c06d90001400050003400070004c004f0045400110011c000b0001c000700274002f00094000d0007c00070001c006d0002c0005000f400130001c001700014002900034002b0001c00070001c000d0001402d7000d400070001c009700014000d0002c00670001c00070001c001f0005c00590018400250001c000b0003400050012400f1000440007000bc001300034007f0002c00650001c000d000a40005000ac00170001c00070022c000b000ec00670007c00470001c000700074003d0013c00530002c00070009400350010c002500044000d0001c000700014000b0003400130020c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_856 : Span 7 856 984 := by
  apply block (n := 128) (bits := 0x34004f0001c000700074000d0004c004300044000b0001c00070010c000d0109c001f0001c00070005c00970002c000d0001400070001c00110003400050001400050001c00070001c001d00034001f0027400070001c000d0001400170002c00430004c00070007c000d0001400050001400070001c000b000f40005000140025000a400070001c00490007400130002c000d0001c00070001400050003400050001c00070001c000b00044001f0003400070001c00070004c0071000d400050002c0007001ac008b001fc000d0001400110001c0007000ac000b0034c00290001c00070001c00050003400050001400610001c0007000440089000ec00050016400070001c000d00194000b0004c00070001c008300254000d004540011) (extra := [])
  · simp
  · decide +kernel

theorem blk7_984 : Span 7 984 1112 := by
  apply block (n := 128) (bits := 0x440013001ac000d000ec00070011c009d0005c002b000ac000d0001c002f0046c00d30002c00110001c00070004c00e5000a401750003400070001c000b00014000d0028c00170001c000700044005300724000d0002c00130001c006100034004900194001d0001c00070029c000b000340011000ac00350001c0007007cc00c70004c00050002c00070001c000d0016400050018400070001c00070007c000b0052c00430007400070003400130022c00ad00014001f0001c006d0003400110001406f10001c00070001c007f0007c000b00034002b0001c0007001c400050005c001f0003400070002c0013000d4002f00094006b0001c00250007c004900094000b0012400070014c00110020c003d000ec00170001c00070002c016f) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1112 : Span 7 1112 1240 := by
  apply block (n := 128) (bits := 0x1c000b00014001f00034003d0001c0007000ac000d0001400050002c00070001c00130001400250001400970013c000700034000b0001400490004400290001c00070003400430001400050002c00070001c00c10001400050003400670001c00110005c000b00014002f0003400070001c002b000ac00130007c00070001c001d00014003d00044000d0001c00070001c001f000f4000b000a400070001c00650004c003b0003400350001c00070002c000d0014c00050025400070001c001f00074000d00094000b0005c0007001fc008900044000d0007c00070001c004f0002c0049001b400590001c00070001c00050003400290004c000b0001c000d0118c001d0007c00830001c00070001c000d0002c00050025c00070001c003d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1240 : Span 7 1240 1368 := by
  apply block (n := 128) (bits := 0x4c00110001c0007000f400a300184000d0002c00070004c0017001b400050001400710001c000700044000b0003400050001c0007000ec004300014001f0003400130001c0007000a4000d0005c00110001c00070001c001300074000b0014c00070001c000700034001f0004c0047000ac00070002c005900034006d0022c00170001c000d0031c009500664000b0001c00070019c00130009400110001400250001c00290002c000500014000d0001c00070005c002f0022c003b00224000b0001c00c100014001f0003400050010c00070001c00050002c00350003400070001c000700014001100014001300274000700094001f00014000d0138400bf0001c00070003400050002c000d0004400070001c00a30003400530005c001d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1368 : Span 7 1368 1496 := by
  apply block (n := 128) (bits := 0x7c001700d5400590001c000d000ac002b00014050b0004400070001c003500094000b0031c003d0001c00430007c002f00304001d0004c00070002c0011004e40577001c4000d0001c0007000ec004700034000b0001c00070025405bf0007c001300034008b0001c00170002c002b002fc00250007400070001c0043008ec000d00014000b0001c00110004c014b00014006b000d40007000bc00050002c003d0001400070001c008900014009d0004401b70001c00070001c000d0045400250010c00530001c00070001400670002c0017001fc000700034006d0029c05170004c00970001c000b0003400b30011c00050001c000700074008300044001f0002c002f0001c00ad0013c00130001400050003400070007c000b018f4000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1496 : Span 7 1496 1624 := by
  apply block (n := 128) (bits := 0x2c002900044000d0007c002b0001c0007000bc004f00014000b0001c00070005c001f0003400050001400110001c00470002c003d0003401b70001c00070001c000d000f4002500014000b0001c001d0004400170004c02dd0001c00070003400610002c00710007c00070001c0053001b40065000140011002cc00070001c001300c0400a70005c00070001c00070007400250002c0005000340007000440025002b4000d01d2c00070001c000b0025c00050010c000d0001c0007000f40005001ac00110002c00070001c002b0011c001d0003400130001c00070001c000b000140097000bc003b0001c00250005c000d0020c007f0002c00070001c00050004c000d0019c00490001c000700034000b000740005000a400070001c0313) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1624 : Span 7 1624 1752 := by
  apply block (n := 128) (bits := 0x1ac00070018400b30005c002b000a4000b0001c00070001400110001400050003400070001c00050002c009d0029c00070001c008b0001403fd00124000d0004400070001c06bb00034001301b3400070001c00070019c001f0002c00b5000bc00070001c0011000ac001d0009400df0001c000b0004c000d000ec00970001c00070013c001f001c4000d0002c00070001c000700034067f00014006d0007c00070001c000b0010c00050007400070001c000d002d4005900094003d0002c00070001c000d000a4002f0004c00070001c00070014c000b00044000d0001c00070001c001f0012400c500014000d0001c006b006340013000d400050001c00070001c00bf00014000b0003400170001c000700094000d0018400250001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1752 : Span 7 1752 1880 := by
  apply block (n := 128) (bits := 0x14001d0031c000700194003b019e4000d0012400130001c00290003400050002c00050001c00070001c000500044006b001b400e90001c000b000d400b50004c002f0007400070025c006100314003d0002c00110001c00070005c0005000f4001f0001c0007000ac000b00224000500014000d0001c00070004400970014c03370002c00070001c00050009400170003400250001c00070010c000b0001400110001c00070007c0071000bc000d0012400350001c004900034007f0012400130005c000700044002b00034000b0001400290001c0007000f4007f0003400250001c00070002c000d0004c001100e5c004f0001c001700014000d01d14000b0001c000700034001d0001400050016400070001c00130002c001f00254004f) (extra := [])
  · simp
  · decide +kernel

theorem blk7_1880 : Span 7 1880 2008 := by
  apply block (n := 128) (bits := 0x14008b000ac002b0004c00070001c00170009400970002c00070001c001d00014003b0007c07510014c00070001c000b00014000d0001400070001c00070003400110005c00650002c00070001c00050003400050001400890001c003d0004c000b000340025000440007000d4000d0011c00d30001400170001c00070001400290007c00d30001c000700034001100184000b0012400070001c000700164001d006940005000ec00070002c004f0007c00250004400070001c0007001fc002500014000b000340007001c4009d01024000d0001400070001c00110002c001300074000d000f400070001c009500034006d0038c000b0001c00a3001fc00050003400050001c00070004c00250002c00470005c00070001c000700014000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2008 : Span 7 2008 2136 := by
  apply block (n := 128) (bits := 0x1c002b000ac002f0004400c10002c00070003400e30019c00050066400070001c000700034000b0004c00050005c00070001c006100014001d0003400070001c00b300224001f0031c00050003400070011c001300044000b003bc00070001c0017000ac0049003a4000d0001c00070002c001f0003400050007400110001c00070019400c700034000b0009400070001c00ad0005c004f0003400070001c00070002c000d0001400130028c00070001c006700014000d0007c000b0001c000700034002b000ac00110001c00070001c00c50002c00610020c002f0001c000d00014003d002d400290001c0007000440047000f400590001400070001c00130025c003d0002c00bf0012400070001c00490001400110007c000d0001c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2136 : Span 7 2136 2264 := by
  apply block (n := 128) (bits := 0xac00070001c00070007c00250003400710007400070005c000d00014000b0003400070001c004f00304000d002b400890011c00070002c0053000a400490039400610001c00a70003400170046c000b001b40007003c400350003400a300094002b0001c000d0002c00110001400b50010c00070001c003d002fc001f0005c000b0001c005900274010f0001400950004400070007400290002c00670004c000d0001c000700014001f0003400050001c00070001c00110009400050003400650001c0007002d400130002c0097000d40007000ec001d0013c000d0004400070001c000b0005c00e50034c000d0001c00070004c01c90003400050002c00fb0001c001100094001f0022c0025001c400070001c000b000740017001840013) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2264 : Span 7 2264 2392 := by
  apply block (n := 128) (bits := 0x5c00050039400070001c00110028c004f0004c000b0001c000700224004300014000500014000d0001c00070002c00d3000440017000bc00070001c00130007c00d300034000b0001c010700014000d0001400050038c00070001c002b0002c000d0010c003b0001c000700034001d00014000d0001c00070001c006d0003400ef00274001f0001c00350009400050002c00130013c00070001c000d0014c002f000a400110001c000b00014000d0007400470001c00070003400050004c002b0002c00070001c00070004400970005c00250001c000700094000b00164002500034007f0001c0013000ec006b002cc00110002c00070001c0043001940029000d400170001c0007000bc000b000f4000d0004c000700044004f00034002b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2392 : Span 7 2392 2520 := by
  apply block (n := 128) (bits := 0x1c001f000340013000f4000b0001c0007001b4000500034002f0001c000700044000d0002c010f0031c006b0001c00950004c000d00db400050001c000700034009d000d400110007400070001c00070005c00710002c00250001c00070001c001f0001400c70003400070001c000b0001400670007c00f10003400070001c0005000bc00170002c001d0001c001f00124001100184000d0025c00070001c000b000340025001b400070001c00290001400130003400c10002c0007000ac00670001400830003400070001c006100014000b0007c004f0022c00070004c001100014000d001fc00ad0001c00170003400050004c00050001c0007004040025000ec000b0004400130001c000d0029c00050022c0005002d400070002c002b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2520 : Span 7 2520 2648 := by
  apply block (n := 128) (bits := 0x3400070001c0017002cc001f0004400670001c0007000f400050002c000d0031400070030400130003400250043400070001c000b00014006100034006d0001c00070001c000d0010c00050002c00070001c000700014000d0004400290001c000700074000b00124000d0001400170001c00470003400df0028c00130002c0007002b4002500034000500a8400070001c000d0034c000b0010c00050001c00070005c001d00044040f0019c00530001c00070001400a7000a4002b0020c00070001c005900014000b00094000d0001c00130030400170003400610007c00070002c000500074007f0003400350001c000700044000d0019c000b0004c00070001c019900124000d0005c00490001c00070002c0029000ec0011000ac0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2648 : Span 7 2648 2776 := by
  apply block (n := 128) (bits := 0x1400050043c00070001c00290003400050002c001f0001c000d0004c00ad0001400110005c0007002d4000b0007c00350025c00070001c00070010c001d00124000d0002c0007000440025005d4004f00094000d0001c00170007c000b0029c017b0001c0007000a400050022c00110003400070001c000700014004f0007400430001c00070001c006b0005c000b0028c00070001c0071003c4001300094001f0001c00070002c003b00034003d0097c002f0001c0083000ac001100034000b0001c00070004c000d001fc001f0019400430001c00070002c000d001240005000440007000340005001fc000500014000b0001c0007000940101001b4001f0007400070001c00110002c00050003400070001c00fb000ac002b0004c0035) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2776 : Span 7 2776 2904 := by
  apply block (n := 128) (bits := 0x3ec00530007c00a70002c00070005c001100014000d0007400070001c001f00034000b00094000d0019400070010c033d00034004700044004f0001c00070001400170003400c70001c00070001c000d00014000b000ac001d0001c00110001400350007c00130001c00070002c00050009400290005c00250001c000700394006700044000b0001c00070001c008b0004c006d000bc00070001c00070002c00050027400c50003400070016400050020c00c1000ac000b0001c00130014c003b0037c000d0001c00070009400ef0002c00250011c00070001c001d0005c009d00034010f0004c00070013c007f0007c00950003400110001c00d300184000d0002c00e90001c00070001c00650001400130001400070001c000b000340025) (extra := [])
  · simp
  · decide +kernel

theorem blk7_2904 : Span 7 2904 3032 := by
  apply block (n := 128) (bits := 0x1c00070004c0005003140005000bc00070001c0047003a4000b000d400070001c002900044001f0001400170003400070002c000500014000d0016400070001c0007002cc000500d54000b0001c0007000ec002b0003400a30004c006d0001c009d0002c00650003400050007c000700044001d0022c002f00034000b0001c0007002fc000d0001400050046400070001c00170002c00110007c00070001c00070003400250013c00830001c00070004c001f0007400430019c00f10001c000d0025400050002c003d0001c00070001c00b50013c003b002b400130001c000b000bc001100544006b002240007001fc002500964001d0002c000d0001c00070001400590004c00430004400070001c000b000ac002b0003400070001c0097) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3032 : Span 7 3032 3160 := by
  apply block (n := 128) (bits := 0x3400070001c00070019c000d00014000b0004400070001c00050041c00250027400070001c006b0002c0005000a4001f0001c00070001c001100034003d00014000b0001c000d0005c0005000740013000ac00070001c000d0002c008b0004400070001c0007000ec0049005ec000d0009400070007c00250004c001700c04000d0001c0011001b400290002c001d0001c00070011c008b0001400050003400070001c000b0073c00430004400610005c00070001c0097005bc000d0002c00070001c00250031c03130009400530004c00070001c000b0003400050001400070001c0017000a401150025c003b0002c0007003bc000d000440013001c400070001c010f00014000b0001400df00124000700034004f0005c00e3001b40011) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3160 : Span 7 3160 3288 := by
  apply block (n := 128) (bits := 0x4401370010c000b0001c0007002b400050003403130001c00070001c006d0002c00590003400110001c000700014000d0005c00050037c00070038c002f00014000d0004c00070001c00e900044002b0002c0119001ac0007000f402c500034069d0025400170001c000b0001400130003400110011c00070001c000d0007c00e50002c00070001c00070001400c50009400d3000a4000700034000b0009404450001400d30001c001d0003400c1000ac006d0002c00070001c00610001400110022400130001c00070079c000b00014004f0003400070001c0529003c400650010c003d0001c00070007400430004c000d001fc00070001c000500034000b0005c003b0001c00070007c001100034002b0043400070002c0013000140071) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3288 : Span 7 3288 3416 := by
  apply block (n := 128) (bits := 0x74000d0097c00050013c01070001c003b0012400110002c00490005c00070003400530001400610007c008b0001c000b000340095000140013000440007004cc001d000a400050002c00070001c00170001400050011c003d0003400070001c000b0004c000d000f400250001c00070009400050028c000d0002c0007002cc00050005c006b00044002f0001c00130082c000b0003400050001c00070001c002900014015d0003400070001c0011000d4000d0007c00170004c000700094000500274000b0019c00070001c001f0003402e300044007f0001c00070002c00430043c00130007c00070001c000d00bbc003d000bc000b003940007000a4009d0018400b50007400070001c00070002c00250007c011b0001c0007001940017) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3416 : Span 7 3416 3544 := by
  apply block (n := 128) (bits := 0x1c00070005c00050016400b30002c00070001c00e50004c000500034001f003bc00070001c000b0004402590004c00070001c00070011c000d0010c00250002c00070001c0005000ac001f000ac00110001c012500034000b00a0c001d0001c0007001c4003d0003400350005c00070001c000d00044001f0001400e3003a400070004c000d0014c000b002d400830001c00070012400250022400110007400070002c00610031c001f000a4000d0001c0067001ac000500034000b0027400070004400050010c00ad0003400070001c00590002c001f0004c00050001c0007000d4002500014000d00094000b0001c000700404010d001fc000d0013c00070001c00130002c00170034c002b0001c00070031400050010c014b0007c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3544 : Span 7 3544 3672 := by
  apply block (n := 128) (bits := 0x3c400670002c00070001c000d0007c00250001400b50001c00070025c000b000140013000d400070001c00050010c00050014c000d0001c00070007c0011000340005004e40007000ac002b0004c000b00034001f0001c0007000a4000d0001400590004400070002c002500124000d0001400430001c001300034009d0037c000b000f400070020c00110003400050144400070001c00070002c00350003400050004c0007004dc000d000ac000500044000b0001c002500074000d0005c010f000ec00070003400050002c00130087400070001c00110046c007f00014001f0001c00070001c00a70019c00530003400170001c00070004c001d0002c00050003400070001c002b00094003d0001400490001c000b0012400bf000f4000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3672 : Span 7 3672 3800 := by
  apply block (n := 128) (bits := 0x494000500044003d000a400070001c001d00034000b0004c00070001c00610010c006b0003400050001c00070002c000d000bc00050009400070001c00070005c001300124000b0001c000700034000500044003b000d400070001c001f0002c0005000140029001b400070004c00050022400170013c000b0001c0007000140083000940005000340007002fc00050002c001d0001400130001c002f00044003d0007c000d0005c00070001c00050003400e900014014b0001c00070038c00610002c00110001c00070037c00350007c021d0007400070001c000b00094000d0012400250001c00070004400130019401010002c00950001c00070003400050007c01e7000bc00070001c000b0005c0011001ac001d0001c000d0041c0029) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3800 : Span 7 3800 3928 := by
  apply block (n := 128) (bits := 0x1c0007000f4001f00094000b0003400070001c00290039400110012400070001c00f10002c00670005c000d003ec00070013c00c10004c00a700f94000b0001c0053000ac00b30003400130001c0007001ac000d0002c00430045400170001c001300184000d012c4003b000740007000a400670001400470020c00070001c00070003401f30002c00050004400070005c006d00034017500014011b0001c000b0004c002b000ac00a30007c00070009400110034c00130002c00070001c00490001400170025400710001c00070001c000b0025c062b00044000d0001c00070004c004f00034002f0002c000700074001f001b400050003400070001c00110022c000b000ac00970001c00070001c005900014000d0011c00070001c00ad) (extra := [])
  · simp
  · decide +kernel

theorem blk7_3928 : Span 7 3928 4056 := by
  apply block (n := 128) (bits := 0x4c000b0001c00110003400d30052c001f0005c00070001c00050002c0005000a4003d0001c000d0007c00130004400250001c00070001c000d011740005000ac002b0001c00170022400430002c000d0001c00070004c00470028c006d0019c000d0001c000b000140005003bc001f0001c00070001c05170004400290002c00130001c006500074000d0001400e50001c00070001c000b00014000d0012400110001c00c10014c00610004c00170002c00070007c000500034010d001b400070001c000700044000b000bc001f0001c00070025c000d000a400050009400070001c0139003a4008b001c400110040400070003402950011c000b015dc00e30001c002b000ec00970007401070001c00070002c001700a84009d0003400bf) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4056 : Span 7 4056 4184 := by
  apply block (n := 128) (bits := 0x1400250003400070001c00a3001c4000d0002c00610001c00070004401510004c000d0001400070001c000b0003400170007c00890001c00070001c00430003400110002c00070001c00130018400250014c00ad0009400070001c000b0046c001d0005c00070001c00070020c00490028c00350002c000700034010f0001400050010c00070001c000700034000b002fc00050001c00070001c009d000ac00130007400070001c002500014002f001ac0005000340007000f400050007c000b0019400070001c00070004c01250022c000d0010c00070002c00110003400050013c001d0001c006d000d4000500034000b002cc000700164000d00094001700044001f0001c00c70002c000d0013c0005001240007000bc00d3000ec000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4184 : Span 7 4184 4312 := by
  apply block (n := 128) (bits := 0x3400bf0111401330002c00070001c000700034001300014001700194000700224000b00014002f0009400070001c0011005740067000a400950002c00070004c00050001400490001400070001c000700014000b00044000d0018400070034c04d5004e400830031c00130001c00070034c00050003401330001c00070001c001700094000b0016400070001c0007000bc000d0004c009d0001c00070002c002b000440035004f400a70001c003b00034006d0005c000b0011c00070007400130003401610007c00110001c000d0002c00050027400130001c00070001c006b00014004900314000b0001c01010004400490007c000d0001c00070041c001d0002c0005001fc000d0001c001f000140005001b400110001c00070005c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4312 : Span 7 4312 4440 := by
  apply block (n := 128) (bits := 0x2c00070001c000d0004c0089002cc00070001c001d00164000b0001400110001c00070001c018d00014000d003a400070001c0013000340097000ac002b000ec0007000440005001b4000b016b400250001c000d0007400650043c001f0004c00070002c00f10010c00110019c00070001c002f003c400b500494000b0001c00070001c014b0013c001300014000d0001c01190002c001d0011c002b0005c000700094019900014002500034000b0001c00070004c00110010c00490001c000700124003b0002c000d0052c00070001c0017000f4003500074000d00044000700574003d00034001f0001400070001c00070001400250002c0029000ac00070001c000d0005c007f0004c00070001c000b00014001f00014001d0014c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4440 : Span 7 4440 4568 := by
  apply block (n := 128) (bits := 0x2d4000d0025c00070001c001100304000b001b4000d0001c003500094013d0005c00250001c00070002c01f300014001d0003400070001c002b000ac000d00014000b0013c00070001c008b0007c000d0027400130001c00110002c000500394000d0001c00070001c000500034005900074000b0001c00070011c002500044010d0001c00070005c000d0002c00a3000d4001f0001c0007000ac000d0001400490001c00070003400130010c0061006dc001d0001c0007003bc00170002c002f0001c00070014c00250004400050003400070001c000b0007c003b00014033d0003400070018400c70040401070002c00110001c004f000ac002b000ac000d0001c0007000a4000b001fc00050001400070001c000700044004700034001f) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4568 : Span 7 4568 4696 := by
  apply block (n := 128) (bits := 0x13c000500034000b0005c00070001c000d0001404cf0001400070001c00130002c000d0039401250001c00070003400050022c002b000ac000b0001c00170028c0025002b400110004c00070001c00fb0002c01e70007c00290001c00070001400e900014003d00034000700044001f0005c0013000f400070001c006b00304015b0002c000d003c4000700074061f000340011001c4002b0001c000b0004c00050003400170001c00070001c000d00014004f0002c00070001c00b300014000d000d400050016400070001c000b0031400650037c00070001c00070003400110007c00430002c00070001c007f00094003b0004c00070001c000d0059c000b0001401390004400070058400170007400290196c00490001c00a7001240013) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4696 : Span 7 4696 4824 := by
  apply block (n := 128) (bits := 0x1c0007000d4002900634000d0004400070004c00250002c001f0009400070001c00070007400170003400650019c00070001c0011000ac00050011c00130001c000700014000d0002c00830001c00070001c008b00164000d0004400070001c000b00034001d0004c011b0001c00070001c003d00034001f0002c00350001c000d000ec002f0001400050001c00070010c000b000ac00610001400c10001c000700e2c001f0004400b50002c00070001c000500014007100014000d0001c00290005c000b00034006d0025400070001c001f0054400530003400470001c00ef0010c000d0012400130007c0007000bc009700044000b000ac01750001c00070003400890046c003b0001c00070002c00050003400250007c00110001c0059) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4824 : Span 7 4824 4952 := by
  apply block (n := 128) (bits := 0x22c00610001c000d0030404930002c0017000a400070043c000d0011c00130012400110001c000b00014004f0001401610004c0007000d400050022c00430002c000d0001c00070004400df00034001f0001c00070001c000b003ec00130003400e50001c00670007c00a70001400110002c00070001c001700014000d00014001d0001c00070004c000b0031c000d0001c00070004400050003400950001400070001c00070001400f10005c001f0001c0007004f4000d00304000b0025c00070001c00490007c00c7000a400050001c00070002c0005001c4006b0004c00170001c00e300034002500014000b0022400070007c002b004dc003d0003400ad0001c001d0002c0011000f4001f0003400070005c006100014004300014000b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_4952 : Span 7 4952 5080 := by
  apply block (n := 128) (bits := 0x14000d0002c00070001c00bf0003400110029c00250001c00070001c000b00034008b0010c00130001c001f0005c002b00034009d0002c00070001c000d0001400050007c010d0001c002f00014000b0004c014b0001c0007000340011005740017016cc00070001c00070025400250007c04bd0010c0007000a40013000f4000b0004400070001c009700014003d000ac002b0003400070002c001d0019c000d0012400650001c001100014009d000ec000b000bc00070031400250045400050028c00070001c00170002c01070003400130056c00070001c008900074003500034000b0001c000700184000d000ac002b0049400070001c00710002c017f0001400070001c0007000340043000940005001fc0007000f4000500044001d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5080 : Span 7 5080 5208 := by
  apply block (n := 128) (bits := 0x1c013900014001f0022c00ef0001c0007000f4000b0005c02f50003400070001c003500044000d000a4013d0001c009d00014001d0020c000d0009400070001c003b00034000b001ac00110001c000700014006d0003400050001c00070002c000d00ea400fb0010c00070001c000700044000d00074000b0007c00070005c016f002cc00290009400070001c00250002c001f001640011000d400070039400050003400050007c000b0001c000d009dc0017001b4001d0001c000700044001f0002c00050004c00e90001c00070001401e70034c00670001c00070001c023b0009400110005c000d0001c0007000ac00130002c007f0007400070001c0043000bc000500034004f0001c000b005740035005d4007f0012400070004c001f) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5208 : Span 7 5208 5336 := by
  apply block (n := 128) (bits := 0x5c000700304015b0010c000b0007400130001c00070003400d300014006d000f400070002c006700434002b000ac00830001c000d0001400110004c000b001c400070001c00e30069400490059c001d0001c00350002c003b0010c0047000440007002d400130005c001f0031c000b0001c000700584006b000bc0005001b400070007c00110002c002b0003401150001c00df00014000d000f40017002fc00070001c0005009dc000d0004400070001c00890009400050002c00130041c00070001c004f00034001f000d400070001c000b0018400050003400a7000ec00070001c000d0004c00490002c00290001c00430001400530004400050011c000700034000b011a400250046400070001c001300074010f001fc00050002c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5336 : Span 7 5336 5464 := by
  apply block (n := 128) (bits := 0x44000b0004c00070031c0175000d400bf0003400070001c00070002c001700e5c00490001c000700074002b000f4000d003bc000b0001c0007000340047000a4000d0001c00070001c00050002c00050005c00070001c00070004c002f0019c00710001c00070001c000d00014003b003ec00110001c00650001400590002c004f0029c000700034002b0007c00250037c00070001c000b000440029002240053003140007001ac006d00074015d0002c00070001c003d0005c0005016540011000340007000bc000b0052c000d00014001f0001c0007006dc00130011c000d0002c000700044002b000ac0017002b400070001c0007000a4000b00034001f005fc00070004c000d001b4001100274008b0001c00070007c000d00014015d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5464 : Span 7 5464 5592 := by
  apply block (n := 128) (bits := 0xec001d0001400170007c00070003400e90002c00110001400070001c00470003400830004c002b0001c00070063407270001400050003400070001c004f000bc02650002c0005000340007004940013005ec000d0001400070001c000b00454001100014000d0001c00070001c001700034006d0002c00070001c01330034c000500034001d0004400070001c000b0010c00c10007c00670001c000700124000d0005c00130002c00070001c001100014000d0019400350001c000700034000b004f4003d0007400070001c009d0004c01190004400170001c000d0037c00050040400670001c00070001c000d0013c000b0043c00a30001c0011001fc00950009400290014c00070002c00b50025c017b000bc000d0001c0007001fc0005) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5592 : Span 7 5592 5720 := by
  apply block (n := 128) (bits := 0x1c00110001400df0002c00050019400070007c006b000ec00130020c001d0001c000b0005c000d00044001f0009400070010c002500014000d0002c00070001c0007000340005000f400b30001c00070001c000b000a400170056c00070001c000d0016400050052c006d0002c0007000d4000d0004400430009400fb0001c0025000ac000b0009400c70005c00070001c0061002d400050004c000d0001c001d002fc00710028c00050013c00070014c002900c4c000b0003401610001c00170004400130031c00430018400070002c003d00094000d0013c00970001c008b00074001f000ac000b0001c00070004c006500034002f0001400070001c006d0002c0061001ac00050001c000700044000d00124000500394000b0001c007f) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5720 : Span 7 5720 5848 := by
  apply block (n := 128) (bits := 0x2c007f0001c0007004cc00050004c00f10046c000700044000b0007c00b50019c000d0001c0007000140035000ec01150002c00070018400130013c00110003400170001c00070007c000b0012400050001c0007000f400a30014c000d00014001f0001c00070013c00430019c002f0001c00070005c024100034000b0011c00070001c00070027400110031400130001c00070002c000d0046400050041c00950001c01370007c001700964000b0004400070003400050004c001d000a400070001c00070002c00e30001400050001c00070001c0011000bc00970005c000b0001c0013000ac018500124001f0003400070029c00d30002c00250004400070001c017f0007c006700014000d0004c00070001c0053000340029000140047) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5848 : Span 7 5848 5976 := by
  apply block (n := 128) (bits := 0x3400130004400070001c00070020c000b00074020b0010c00070001c000d000ac002b0007c00250001c00110004c000d00bd404810001c000700034001f0025c000b000ec00070001c005900224000500044001d0001c00070002c00350005c0005000f400070001c001f000a400a300254000b000340007000940061003bc002b0004c00070001c00070002c00c100014000d0007400070001c00a700044000500664000b0001c00070039400130003400050001c00070001c002f0002c00530003400110001c002901204000d001240005000d400070004c00050007c00ad000ac00070001c007100034003d0002c00050001c0007002cc00170003400470001400130001c000b0031c0005004340011001640007000740125005ec0061) (extra := [])
  · simp
  · decide +kernel

theorem blk7_5976 : Span 7 5976 6104 := by
  apply block (n := 128) (bits := 0x454004900274000b0010c00710001c0007000140017000d4000d000a400070002c001300034007f004dc015d0001c0007003c4002f00034000b0054400070004400950029c001f0005c00070001c00070002c000d000140005000ec00070001c011901b34001100014000b0001c001d00034001f000140013002b40007000ac002b0002c00b301d2c006d0001c000d0019c004f0022c00050052c0007000bc00250004c0005002fc00070001c015b0005c00110002c000d0007c00070059c004f001840065002d4000d0001c000b0022c001f000a4070900044000700404002b000ac00170002c00070001c000700014001d0009400050004c00070001c000b00584000d000d4002f0001c00070003400c500014000d0002c00070001c006d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6104 : Span 7 6104 6232 := by
  apply block (n := 128) (bits := 0x20c00070001c0011001fc00970001400070001c000d0002c00bf000ac0065000940007002240029001fc00e300044000b0001c00070007c00050001401750001c00070001c01330002c033d0010c000d0001c001100e2c01510003400050001c00070068c00170001400050003400070001c00250031400490002c001f000f40007000a4000500014000d0001400d30001c000b0003400130005c00df0001c00070001c00ef00034001f0002c00070001c0007001b401330003400050001c00070004c000b0004400670007400170001c006b0013c000d0010c00a30002c000700034004300014009d000bc00110001c010d00034000b000f400590001c00070005c0005005fc001f00034001d0001c00070004400490004c0025000340007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6232 : Span 7 6232 6360 := by
  apply block (n := 128) (bits := 0x11c00350001c00070001c00130002c000d0007c00070001c002b00044000500014001d0001c000700464007f0003400b5000a401b10001c00070018400050002c00110001c00070001c000d0009400170063400f10001c000b00194000d0001400130007400070003401990007c01750002c00610001c0007000ac002b0041c00050005c0007000ec000b0004c00110003400070001c000700094003d0007c00470002c000700274021d003a400e50001400070001c001300a54000b0013c000d0001c00070001c07270007c002f0043c00070001c0007000ac001100034006d0004c000700074000d0005c000b0003400350001c00070007c000d0001400050004400070002c0191001fc001300014001f0001c003d0003400050010c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6360 : Span 7 6360 6488 := by
  apply block (n := 128) (bits := 0x4c001f0002c0005000440007001fc003d00094006d000ac00250001c000b0009400050014c00490003400070001c00110010c00350002c00170001c001d001ac0139004cc000d0007c00070001c000b0019c00050004400070001c000700014001f00034009d0002c00070005c000d001c4012500034002b0001c001100074000b00014008b0001c00070001c001f00014000d0004c00650001c00070003400170004401510069400070004c0005000bc000b0029c00070001c000d0010c001d0001400490001c00070002c0137002b400490005c00130001c000700014005300164000b0037c00070001c00130004401150034c000d0001c00c50002c004f0004c00950001c0007001b400250010c014b00034000b0001c001f00904000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6488 : Span 7 6488 6616 := by
  apply block (n := 128) (bits := 0x1c000700124000d0013c001f0001c0007005ec000b00074000d0001400110001c00170003400d3000bc010f0002c00070022c00050013c00d30001400070001c000d00044000b000a40013002cc00070007c000d0005c001d0079c00a70001c00470013c00350030400110043c000700164002b0004c000b00014000d0001c00b50001400f10003400170001c00070002c002500014001f0003400070001c0013001240029000f4000b0001c00070001c0005000ec000d0001400070001c00070002c009700184000d0004c00070001c018500034002b00404000b0001c00e90001400df00094004f0039400070001c000d0002c00130025c00070001c0061000a4001100014017f0001c00070003405b30020c004f0030400070001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6616 : Span 7 6616 6744 := by
  apply block (n := 128) (bits := 0x164000d0001c00e5002d4000b0059c002b0009400070001c008b000f400050003400070001c00070082c003d00194043f0004400070001c0283000f4000b0004c00470001c003b0003402f5006bc000d004dc00070002c00110003400430009400070001c00250052c001300584000b0001c0007000bc000d00124011b0004400070001c00c10002c000d0069400c70025c0007000340035000140115001ac000b0001c00110005c00fb0192400e3000a4000700074010d0002c00050003400130001c000700014005900044001f000340007000ac002b00014001700014002f0001c00070007c01150002c000d0014c00070010c001d0003400050001401bb0001c000b0009400890003400250005c00070001c001300044016f0002c0049) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6744 : Span 7 6744 6872 := by
  apply block (n := 128) (bits := 0x22c000b0007c00070001c001d000ac002b0019c007f0001c00070002c001f0004400470144400070001c00c700034000500094000b0001c00070001c01750009400050003400110001c010f0002c0043000d401a50003400070037c00170004c004f0007c000b0001c006500044002b000ac000d0025400070001c001f0002c01330001400070001c001300094001d000340011001b400070014c000d0034c00430003400070001c001f00014000d0002c003d0004c00070004400290001400a3000bc00170001c000b00034006b00074002b0001c0007006dc0005004f400110002c00c50001c000d0001400050007c01330022400070005c000b00124008b0046c009d0001c00070004c000500544001d0002c0007000a400050007c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk7_6872 : Span 7 6872 7000 := by
  apply block (n := 128) (bits := 0x1c00470003400050001400250001c00070002c062b000340005001840007005bc00bf00014001d0004c000b0001c00070163c000d000f40005000bc00070046c00430002c00170031400670001c0007000340013000f400250004400070009402830003400250007400290001c000d0028c003b0002c025f0005c00070004c0011000d4001f002cc00070001c000b00014011500014000d0043400070001c00050011c002f0002c000d0001c001700164001f003ec03fd0001c00070001c000b0027404450003400070001c0011000ac000d0004c00a30002c00070001c00890005c000d0019c00070001c00070038c000b0004400610007c0007001ac00130003400050009400070001c0007000bc001f003040017003bc00070001c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7000 : Span 7 7000 7128 := by
  apply block (n := 128) (bits := 0x740007000ec000d0002c002b000ac00e30001c00b3002540029001c400130001c00070001c00050043c002500014000d0001c00430019c00250002c00350016400070001c01670004400050003401070001c000b001b40151002b4001f0001c00070005c000500574000d0002c00110001c00130007c067f006ec000d004cc000700074000b00034003b0013c00070001c00070004400170003400050002c00070001c000d0001400530031c00070001c0161000d4000b003c400110001c000700034001d0001400130005c002b0001c00290040400050009401b1000f400070004400650068c000b001b401250001c002f0004c01370020c01c90003400070002c00d30007400110001400070001c000700c4c0097001fc000b0001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7128 : Span 7 7128 7256 := by
  apply block (n := 128) (bits := 0x2c011b000940007000ac00c70003400110004c00070001c000b0007400a7001b40005000a400070001c000d0001400050002c00070001c001f001fc00130027400050001c000700034000b0005c00050007c00530001c0025003a4001100094003d0002c00070004c002b000ac00350003400070001c01b100634000b0007c00170003400070001c011500014000d0001400130001c005900014000500074000d0001c000700184001100094000b0001401cd0001c00890001400670003400fb0001c00070002c000d000ac00c50004400070001c000700634000d000a4000b0001c0007000d40013000f4000d0022c00830001c00110002c004f0004c00250001c00070001c00670007c00050014c000b0001c000d005740199000440005) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7256 : Span 7 7256 7384 := by
  apply block (n := 128) (bits := 0x1400170013c00130003400070001c000b00184000d0001400430001c007f00014000500044000d0002c00070001c00290004c00050005c00070001c00070041c000b00034016f0001c0007000bc000d0038c00490003400070001c0013001c4000d00014002b000ac00070001c003d00044000b00014001d0001c00070003400050001400250004c00070002c00a30003400050001400110001c000d0005c003500224000b0001c00070001c000d0010c00130007c002f0001c01850002c0005002cc000d0001c00070001c001f01654001700014000b0001c00f10004c006d0025c00110001c00070020c00610002c00490003400070001c001d00014000d0010c00050005c000700044017f00304000d0007c00ad0001c0007000340025) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7384 : Span 7 7384 7512 := by
  apply block (n := 128) (bits := 0x1c000700034000b0001400430001c000700044006d0003400df0001400070001c000d0011c00130087400490001c00070001c011500014000b000a400070001c00070019c015d000ec001f0001c00070002c0017007240061000d4000d0001c00070014c002b00464000b002d400070001c004f001b4001f0003400130001c00710002c00110005c017b0031c00070007c001d00644000d000bc000b0001c00070010c00250004c000d000440007002b400050002c0065005d400170001c0007005440047000ac006b003ec000700124000d00074001f00254015b0001c00070025c00830002c0043004f40007000340025000a4003d0004400070001c000b004e4002f000f400050001c00070001c014b00014001d0002c00070001c0011) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7512 : Span 7 7512 7640 := by
  apply block (n := 128) (bits := 0x34002b0001c006b0005c000d0007c0065000bc00070002c00050004c000d0106c007f0001c001100034001d00014000b0001c00070001c0005000340017001b400070001c00130002c00ad0004400430001c00070028c000d00a0c004f000ec000b0001c00070001400ef00074016f0004c00070003400250002c002f0009400070001c000700034003d000d400a70001c00070010c000500044001300184006d0001c00170012400950002c001d0003400070001c00c5002fc018d00bbc00110001c000b0004c005300094000d0040400070001c00590005c00430002c001f0001c003b0004400050003400c100074000700194000b001ac01c1003c400290001c003500694000d0001400110002c0007000f401bb00094000d0004c0025) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7640 : Span 7 7640 7768 := by
  apply block (n := 128) (bits := 0xac002b0007400a30001c01510002c00130025c00110007c0007003140161000140005001fc000b0001c00bf00014011900014017b00034000700044032b0002c010d0007c001d0001c0025001940005000a4000d0001c00070005c001f000bc00110037c00130001c0007005bc00050002c0053000ec000700254000d0012401390003400470001c000b0022c000d0004c00050073c00070001c009d0009401750002c00070001c00070003400110061400050019c0007004cc000b000d4002b0005c00710001c000d001b401a50007c00050002c00070001c000d0001400050001400610001c001f00094000b0001400250001c00070001c0011002cc0005006dc000d0001c00070007400c7005fc00130034c00070074c000500124000b) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7768 : Span 7 7768 7896 := by
  apply block (n := 128) (bits := 0xa400110002c003b0003400070001c00170025c000d003940005000f4000700074000500094007f0004400070001c00130003400430002c001f0001c00070001c002f0005c007f0068c00950001c000b0022400050012400d30004c0007000ac001d00014001f0002c00070001c019100094008b0004400170010c00070001c000b0001400130013c000d0001c0007003bc001f00574009d0002c0007002d4006700074003d00034011b0001c00070004c000b000f40167000a4000700164002b00044000d006c400070001c01010020c01750038c000d0014c00070001c001700034000b001c400110001c0067000d4001f00034006d0001c00070002c000d0012400050004c00070001c004f00044003b0005c000b0009400070003400f1) (extra := [])
  · simp
  · decide +kernel

theorem blk7_7896 : Span 7 7896 8024 := by
  apply block (n := 128) (bits := 0x4e400070052c0005001c4002900ea4000d0001c000b00044009d00254003b003c400070004c00b50007c006d0002c01af0001c000700014000d0007400110001c000700094000b001fc000d0016400130001c00070003401510022c002b0002c00070004402d70003400050010c001f0001c000700014000b0004c001d0001c00070014c000d0007c0011001b4002f0001c00070005c002500014001f00634000700034001300014000b0001400df0001c003d0007c01330142c002b0007400070002c00290019400170003400070001c00490001400110028c000b000340007003ec010f0011c000d0009400070001c00070002c00e9000bc000d0004400070001c004300034007100014000b0001c00070049400590003400050001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk7_8024 : Span 7 8024 8152 := by
  apply block (n := 128) (bits := 0x18400c1000440007003a4000b0010c010700014001d0001c001300014000d0019400050002c00070003400110014c00bf0007c003b0001c0007002b4000b005ec008b0004c00070001c001700d5400050004400e50001c0007000ac01d30010c015b0003400070001c00250046c000b000bc00290001c001100694008b0005c000d0001c00070002c00a30003400050007c016f0001c001d0004c000500034000b0001c00070029c00490034c00050003400170001c00ef0002c000d0007c003d0020c00070011c000500404000d000a4000b0001c000700034002f00014014b0001c00070005c00530002c00c70004c00070001c000d004f400df0027400970001c000700304000d0009400050077c00110001c00e30046400130002c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk7_8152 : Span 7 8152 8280 := by
  apply block (n := 128) (bits := 0x5c000b00014000d0001c00070004c00c70003400890097c00110001c0035001b400290003401370022c0007001fc001d003c4000b0038c00130001c002500044000d000f400610064400070002c00a70010c002f00724002b0001c00650003400670004c000b0005c00070001c004f0007400c10001400070001c000d0002c001f0001400050001c0007000440013000940053000d4000b0001c001700b1400a30010c000d0011c00070001c00670002c001100014000d0001c0083000bc01250043c00b30007c00070025c003d0005c00050003400070001c002900094000d0002c00130001c00070001c00fb0059c000d0007400070001c000b0016400110001400170001c00070001c001f0003404630002c00070001c002b000ac0049) (extra := [])
  · simp
  · decide +kernel

theorem blk7_8280 : Span 7 8280 8337 := by
  apply block (n := 57) (bits := 0x110007c00050002c0259001b400070013c000d0020c00250005c00070001c000b002fc000d0004401010001c00070003400050001400050002c003d0001c01190003400c1000a4001f0001c00070001c000b004cc00ad0014c00070001c0007000140013008ec00050002c000700074002500044001f000ac01a30001c0007) (extra := [])
  · simp
  · decide +kernel

theorem span7 : Span 7 88 8337 :=
  (join (join (join (join (join (join blk7_88 blk7_216) (join blk7_344 blk7_472)) (join (join blk7_600 blk7_728) (join blk7_856 blk7_984))) (join (join (join blk7_1112 blk7_1240) (join blk7_1368 blk7_1496)) (join (join blk7_1624 blk7_1752) (join blk7_1880 blk7_2008)))) (join (join (join (join blk7_2136 blk7_2264) (join blk7_2392 blk7_2520)) (join (join blk7_2648 blk7_2776) (join blk7_2904 blk7_3032))) (join (join (join blk7_3160 blk7_3288) (join blk7_3416 blk7_3544)) (join (join blk7_3672 blk7_3800) (join blk7_3928 blk7_4056))))) (join (join (join (join (join blk7_4184 blk7_4312) (join blk7_4440 blk7_4568)) (join (join blk7_4696 blk7_4824) (join blk7_4952 blk7_5080))) (join (join (join blk7_5208 blk7_5336) (join blk7_5464 blk7_5592)) (join (join blk7_5720 blk7_5848) (join blk7_5976 blk7_6104)))) (join (join (join (join blk7_6232 blk7_6360) (join blk7_6488 blk7_6616)) (join (join blk7_6744 blk7_6872) (join blk7_7000 blk7_7128))) (join (join (join blk7_7256 blk7_7384) (join blk7_7512 blk7_7640)) (join (join blk7_7768 blk7_7896) (join blk7_8024 (join blk7_8152 blk7_8280)))))))

set_option maxRecDepth 4096 in
theorem row4241 : Good 4241 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row4691 : Good 4691 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row4721 : Good 4721 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row4871 : Good 4871 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row5471 : Good 5471 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row6101 : Good 6101 :=
  row_sound (cs := [[41], [41], [29], [41], [89], [29]]) (by decide) (by decide +kernel)

theorem blk11_88 : Span 11 88 216 := by
  apply block (n := 128) (bits := 0x1c003b00094001700044000d0002c00070001c0029000f401c900000000d0001c000700ca4000b0007c002b0001c00070001c001d0003400490003400070001c00070010c000d0025c00000001c00070001c020b00044000b0013c00070001c0007000d4001300694000d0001c00070002c00e5000340000000bc00110001c0007000000000000ec000b000ac00070004c000d0010c006d0027400070001c003d0002c000d00000009d0009400070003400250007c001d002d4000b0001c000700034010f0019c00110001c00070001c000d0002c00170003400350001c00070007c002f0004c002900034000700044008b0097c000d00074001f0001c002500434000d0002c000d0005c00070001c00130003400110046c00070001c000b) (extra := [4241, 4691, 4721, 4871, 5471, 6101])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row4241
    · exact row4691
    · exact row4721
    · exact row4871
    · exact row5471
    · exact row6101
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row6971 : Good 6971 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row8231 : Good 8231 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row8831 : Good 8831 :=
  row_sound (cs := [[101], [101], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row10151 : Good 10151 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_216 : Span 11 216 344 := by
  apply block (n := 128) (bits := 0x3400070001c000700acc00000007400490001c000700124000d00044000b000a400070001c0007000ac00250016400130007c00070002c064d005d4025900a0400070001c000700034001f00094000b0001c00070001c00170004c002f0003400070001c00070002c00110003400000003400070001c001f039d4002900094000b0001c0013000ac002b0005c000d000440007000d401cf0002c0000000ec00070001c000700034005300034003d0004c00070001c00110004400490007c00170001c0007000bc000d0002c00430001c00070001c001f000a400130004400070001c000b00034002b000ac002b0001c00070005c004f0003400000002c00070001c000d0004c000d000d400350001c000700074000b0031c00290007c0007) (extra := [6971, 8231, 8831, 10151])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row6971
    · exact row8231
    · exact row8831
    · exact row10151
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row12011 : Good 12011 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk11_344 : Span 11 344 472 := by
  apply block (n := 128) (bits := 0x13c00670009400070001c00110005c007f0028c000b0001c00070001c004900034001f0004c002b0001c00290002c003b0003400110001c00070007c000d000bc001700034000b0001c000700184000d0009400530001c00070001c028d0002c0047000f400070001c001d0003400430052c00250005c00070004c029500044001f0009400590001c000d00124041b0002c00490001c00070001c000d0009400000043c00110001c000b00074001f00394004f000ec00070001c003d0057400430002c000d0001c00070004400970004c001d0001c00070001c000b0005c001f0003400290001c002b0019c001d0018400110002c0007000940013003c4000d0011c00070001c000700034000b0014c0017000bc000700044018d00034021d) (extra := [12011])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row12011
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row16871 : Good 16871 :=
  row_sound (cs := [[41], [41], [757], [41], [397], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row17291 : Good 17291 :=
  row_sound (cs := [[61], [61], [113], [61], [397], [61]]) (by decide) (by decide +kernel)

theorem blk11_472 : Span 11 472 600 := by
  apply block (n := 128) (bits := 0x1c001d000340035000d4000b0001c000d001c400590007c00130010c000700044002f0002c002b001ac00170001c00070022c0000000a4000d0019c0007000f400470004c001100044000d0001c00070031c00000002c01a50018400070005c00430012402950003400490001c000b0007c000d0064400250001c00070001c0035001b4000d0002c001f0001c000700034001100044000d0004c00070001c000b0003403e50022c00070001c000700a84004300034001f0002c00070001c000d0018400130005c003d0001c00650007c000b000a400670001c00070003400110011c002b000ac00070001c00070004c007f0013c002f000d400070001c000d0025c000b00044001d0001c000700124007100034001f0003400070002c0025) (extra := [16871, 17291])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row16871
    · exact row17291
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row18731 : Good 18731 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row19211 : Good 19211 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row19751 : Good 19751 :=
  row_sound (cs := [[181], [181], [29], [181], [433], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row20231 : Good 20231 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row20681 : Good 20681 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_600 : Span 11 600 728 := by
  apply block (n := 128) (bits := 0x1c0007000bc001f002d4000d0004400070001c001700034006d0002c001d0001c00070001c006500034004f00c4c00070001c000b000440013000d4003d0001c00070001c000d0005c00250002c00070001c008b00000006b00044003b00074000700034000b00184017500164002f0001c00670003400000007c00170002c0007000ac002b0144400df0003400130001c001f00724000b0020c00000003400070001c004300044000d0007c006d0001c0035000d4000d0004c000d0001c00070011c000000034000b0004400110001c000700034003d0003403f10013c00070002c00130012400000003400070001c002500044000d00094000b0001c00070001c010f0007c000d0019400070001c00070002c00e50005c00110001c0007) (extra := [18731, 19211, 19751, 20231, 20681])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row18731
    · exact row19211
    · exact row19751
    · exact row20231
    · exact row20681
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row23831 : Good 23831 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row24371 : Good 24371 :=
  row_sound (cs := [[61], [61], [29], [61], [61], [29]]) (by decide) (by decide +kernel)

theorem blk11_728 : Span 11 728 856 := by
  apply block (n := 128) (bits := 0x10c00130001c00070001c00610014c001f0002c00070001c0049006940025000ac00110003400070001c000b0004c000d0005c00070001c001d0022c001f00094000d0002c000700044003d000a40139000bc00070001c0013000f4000b0003400000019400070001c000d000d4001100094003b0001c000700074000d000ac002b0004c0007001ac0000000f4000b0253400830001c004300034001f00034035b0011c00070002c00290019c0013005bc00070001c000d00044001100124000b0001c00070001c00530009400170003400070001c00070002c05ad0010c000d000440007001840043002d4000d00454000b0001c0007000ec00890007407450005c0007000a400110002c015d0003400070001c007f00094000d00a540025) (extra := [23831, 24371])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row23831
    · exact row24371
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row26921 : Good 26921 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row27551 : Good 27551 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row28661 : Good 28661 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row28871 : Good 28871 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_856 : Span 11 856 984 := by
  apply block (n := 128) (bits := 0x7c000d000ec000d0002c0007001b4001100074000d000a4001f0001c002b00034000b0003400350001c00070001c00000025c002f0004400070001c000d0000001b700094001f0001c00070004c001700184000b0013c00290001c00110007c011b006c4000d000f400070002c006d00164005300094000d0001c0007000ac002b00044000b0001c00070020c00490009400000003400250001c00070002c00650004c001f0001c00070028c000d00274000d000a4000b0001c000700034042700000000d0001c00070001c00130002c001f0037c001d0001c0007000ac002b0003400670022400070005c000d011a4003d0018400110001c000700074000d0002c006d0001c0007000340025000ec0029000d400350001c000b000440017) (extra := [26921, 27551, 28661, 28871])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row26921
    · exact row27551
    · exact row28661
    · exact row28871
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row32801 : Good 32801 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row33071 : Good 33071 :=
  row_sound (cs := [[97], [97], [29], [97], [97], [29]]) (by decide) (by decide +kernel)

theorem blk11_984 : Span 11 984 1112 := by
  apply block (n := 128) (bits := 0x1c00070005c00290022c01330001c00070013c00000004c000b0003400530001c001f00044000d0000000430007400070002c00670010c000d0007c00070001c001300034061f00044000b0001c00070001c00a70003400350003400a30001c00070002c003d0007c00250004c000700044000d000f4000d000ac000b0001c002f005d4008301d2c04630001c000700034010d0002c0011001c400070001c0017000340029000f4056500164000700074000d0066400250003400070001c00290004c004f0002c0059000340007000d400890005c000d0014c00070001c000b000440011001ac000d000bc00070001c001d0007c02390002c00070001c003d010fc00470003400170004400070001c000b0010c00950004c007f0001c0007) (extra := [32801, 33071])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row32801
    · exact row33071
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row35111 : Good 35111 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row35291 : Good 35291 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row35801 : Good 35801 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_1112 : Span 11 1112 1240 := by
  apply block (n := 128) (bits := 0x27400610001c001d000f400130028c000b00044000700034002b000ac00430019c00170001c00070002c001f00274000d000ec00070004c001100164002500034000b0001c00070007400490003400890003400070005c001f0002c000d0004400130001c000700000009d0019c000d0007c0007002cc002b000ac002b0020c004f0001c00110003400170002c00000009400070001c000d11c1400000003400070001c000b00ea4000d00044004f0001c00070001c00130019c00710002c00070001c00b500034123100074002f0001c00070001c000b00034002b0018400070001c000d00254004900094021d0002c00070001c000d0004400110007c00070001c00590010c000b003a400130001c00070001c006b0028c0065001fc000d) (extra := [35111, 35291, 35801])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row35111
    · exact row35291
    · exact row35801
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row38231 : Good 38231 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row38261 : Good 38261 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row38711 : Good 38711 :=
  row_sound (cs := [[61], [61], [1429], [61], [661], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row38861 : Good 38861 :=
  row_sound (cs := [[241], [73], [73], [241], [73], [241]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row40961 : Good 40961 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_1240 : Span 11 1240 1368 := by
  apply block (n := 128) (bits := 0x4400b300000000b0001c00170046c002500034002b000ac00070012400290002c001d0011c00110001c00130014c000d00304001f002fc00070001c004f0005c000d000d4002f0001c000700034045d0002c006b0004c00070001c00250003400430007400070001c000b023d4000d0004400110001c00070007c000d0007400130002c00070001c0007011a4006d000f400590001c000700044000b18dc4003d00000000d0001c00890004c0000000bc00430002c00070001c00350009400110003400470001c000700074000b0000000000001c0007000ac0017001c4000d0030400070001c00530025c001f0013c000d0001c00070010c06d300034000b0004c00070001c00070009400110005c008b0001c00070002c000d0029c007f) (extra := [38231, 38261, 38711, 38861, 40961])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row38231
    · exact row38261
    · exact row38711
    · exact row38861
    · exact row40961
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row41201 : Good 41201 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row41381 : Good 41381 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row41651 : Good 41651 :=
  row_sound (cs := [[41], [41], [197], [41], [541], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row42641 : Good 42641 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_1368 : Span 11 1368 1496 := by
  apply block (n := 128) (bits := 0x1c4007f0011c03590054400070001c0007000ac00110002c000d0001c00070004c00590007c004f0005c000d0001c000b01c2402650009405170004400070001c006700bd400c50002c00130001c00c10106c00430007c006d0001c0007000ec000b00044000d0009400070001c00070020c002b0004c000d0002c000700074069d0003400290004400250001c00610005c000b0022400490001c0007000f4000d0039400470000000070001c001100194000d0004c0097001b4000700034001d00034000b00184001f0001c00070003405ad00044002b0001c00070002c00a3000a4003b0003400070001c0035000d4000000034000b000340007000bc007100074000d0000000070001c009d0002c044500000000d0001c00070001c0011) (extra := [41201, 41381, 41651, 42641])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row41201
    · exact row41381
    · exact row41651
    · exact row42641
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row46901 : Good 46901 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_1496 : Span 11 1496 1624 := by
  apply block (n := 128) (bits := 0x7c0007001fc016f00034002f0002c00070001c001300074001f000340bdd0001c00070001c000b0004400a30019c00350001c002900454000d002b400530002c0007000340017009041b250124c00110001c00070031c000b0a80400250001c00070001c000d0013c00130029c00490001c002b0004401a50005c09890003400070025c004700000000b0007c00070001c00070004c004300074000d0001c00070002c001f000d40025000f400170001c006b00034002500034000b0001c000700044000d00b7400bf0027400070001c001f0002c000d003c4001d0010c00070005c006d0004400110004c000b0001c00070003400b50014c003b0001c00070001c00250002c009d0009400070001c000d0012400130007c004f000740007) (extra := [46901])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row46901
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row50441 : Good 50441 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row51131 : Good 51131 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row51971 : Good 51971 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_1624 : Span 11 1624 1752 := by
  apply block (n := 128) (bits := 0x3401910002c00070004c001d000ac002b000ac00a70001c006d0025c000b0004c000d0013c00070025400000003400170007400130001c0043002fc00110003400a3001c400070001c000d00124000b0003400070001c002f000a4000d0004c00350004400070002c000000224000d000ac001d0001c000700034001f002d4000b0009400070001c0011000ec001d0037c00070001c000d0002c00290000010a50014c00070001c000d00304001f00044000b0001c0007000f4004900cac000d000bc00070022c003d0002c000d0010c000d0001c0011000d4001f003040013001ac00070001c07090012401510003400070001c001d000a4000d0002c00170001c00070011c001f0004c000d001b4003b0001c000b00034006100074000d) (extra := [50441, 51131, 51971])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row50441
    · exact row51131
    · exact row51971
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row53381 : Good 53381 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row54011 : Good 54011 :=
  row_sound (cs := [[61], [61], [17959, 5], [61], [1321], [61]]) (by decide) (by decide +kernel)

theorem blk11_1752 : Span 11 1752 1880 := by
  apply block (n := 128) (bits := 0x3400250004400b5001fc0007000ac002b0007c000b0012400170001c000d001ac000d0012403fd0004c00070002c00c50045400250003400070001c003d0007c018d001b4000b0027400070005c002500044001300094000d0001c00830002c00590003400710001c00070001c002b0007c008b00034000b0001c00e50004c00170019400610001c00070001c001d0002c000d000d400070001c0007000440011000ec002f000a400070001c008b0003400000005c00070001c000700184004f0002c0011000f400070001c000d00074002b0004c00c70001c000b0037c000d00000001f0011c00070003400110034c00490002c00ad0001c00070009400130034c00290001c0007000d4000b000bc00110003400070001c00070005c0025) (extra := [53381, 54011])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row53381
    · exact row54011
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row56501 : Good 56501 :=
  row_sound (cs := [[241], [37], [37], [101], [37], [241]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row58451 : Good 58451 :=
  row_sound (cs := [[601], [433], [337], [101], [433], [337]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row60161 : Good 60161 :=
  row_sound (cs := [[], [181], [29], [101], [397], [29]]) (by decide) (by decide +kernel)

theorem blk11_1880 : Span 11 1880 2008 := by
  apply block (n := 128) (bits := 0x1c001700000009d000ac000b0001c00070001c000d00044000d0007c00130001c00070002c001d00094000d0001c00070001c003b0003405fb000f4000b0001c00070022400d30004c003d000d400070001c000d0002c00d3000f400070001c001f0010c0011000740017000ac00070003400130009407c90007c00250001c00070003400000002c0067000440007002b400490022c00290012400070001c000b000f4018d0007c001d0003400070001c00110010c000d0002c00070001c00650138400350011c000d00184000700094000b000f400670004400df0001c000700bbc003d0003404cd0002c00070001c002f0004c27350003400070001c00110013c000b0005c00970001c0007000a4001d0028c000d0000000950001c0013) (extra := [56501, 58451, 60161])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row56501
    · exact row58451
    · exact row60161
  · decide +kernel

theorem blk11_2008 : Span 11 2008 2136 := by
  apply block (n := 128) (bits := 0x74000b0001c0011000ac004f001fc00430004c00070001c00650002c00250005c00070001c00670030400ad00044008900034000700184004f002540013002fc001d0001c000700164003b0002c000d0001c00070001c003d0003400530028c00290001c000b0004c001f0003400610012400070001c00b300044008b0002c00070001c00a70005c000d00c4c011b0001c00070001c000b001b4000d0004400110001c00070003400710003401510002c000700314008b0039400170004c00070001c000d00044000b000ac002b000ec0007000bc000d0030401390007c00070001c00070003400130025400110005c00070001c001f0010c000b00194000d0001c00070007400970003400f10019c00070002c00490014c0029000340007) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row65831 : Good 65831 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk11_2136 : Span 11 2136 2264 := by
  apply block (n := 128) (bits := 0x7c0043002cc00130001c0007003c4000d0002c001f0001c00070004400f1003a400250063400070001c000b00034006d0004c02b30001c00070001c00170003400110002c00c10001c000d000bc00490037c00430019400070001c000b0019c003b0022c003d0001c0007000a400250005c001f0002c00070013c00610039402c500074000d0001c00070007c000b0003408590001c00070010c00000007400590003400170001c00070034c006b000d400130004400070007c00950034c000b0014c006d0001c0025001c4017500094000d0025c00070002c001100034001d0003400070001c00070010c0049000f4000b0001c00070001c000d003a4001f0004400070001c00130002c0017001fc1f0d0038c000700034014b000940061) (extra := [65831])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row65831
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row68261 : Good 68261 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row69341 : Good 69341 :=
  row_sound (cs := [[3607, 11], [109], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row69371 : Good 69371 :=
  row_sound (cs := [[97], [97], [29], [97], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70451 : Good 70451 :=
  row_sound (cs := [[577], [73], [29], [577], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70841 : Good 70841 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70991 : Good 70991 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_2264 : Span 11 2264 2392 := by
  apply block (n := 128) (bits := 0x1c002b000ac00890002c000d0001c00e9001fc006d0031c0049000a4000700124000b0172c00130003400070001c0011001fc00e30007400000002c00070001c008300000000d00094008b0001c00df0004c000b00044000d0005c00070001c000000034002b0011c00350001c000700664003d00034001d0001c00070001c000d000f4000b0063400070001c001701bc400650007c0067000bc00070002c009700044009d0004c00070001c000700034000000000000b0007400070001c000d0005c0049000ac00110001c00070002c0013000a4010f000340007001ac001d000d4000d002b4000b0001c007100044000d00124000d0016400070004c02a50002c002f00000001f0001c0007006dc007f000340011003ec00070001c000d) (extra := [68261, 69341, 69371, 70451, 70841, 70991])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row68261
    · exact row69341
    · exact row69371
    · exact row70451
    · exact row70841
    · exact row70991
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row72461 : Good 72461 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row73571 : Good 73571 :=
  row_sound (cs := [[409], [37], [29], [409], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row75401 : Good 75401 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk11_2392 : Span 11 2392 2520 := by
  apply block (n := 128) (bits := 0x2c00070001c000d000ec000d0000000170001c007f0014c000b0004c00110001c000700034002900034001d0018400f10001c00070003400430020c00a30007c00070004400130011c000b0003400070001c000700574001f0003400950003400070002c002b0009400110025c00250001c000700094001701a8c000b0010c0007000a4001f0016400b500cdc003b0001c001d0002c00000003400130031400070001c004f004541c990005c000b0001c00b300044000d001b400250001c000700094002b0002c000d0007c01070001c005300034010100cf40011000440007002d4001f000bc00470000000070001c000d0045400a70002c003d0001c00070001c0011000440061000f4006b0001c000b0005c001d00544006d0004c0007) (extra := [72461, 73571, 75401])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row72461
    · exact row73571
    · exact row75401
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row76091 : Good 76091 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row76961 : Good 76961 :=
  row_sound (cs := [[61], [61], [61], [61], [61], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row77951 : Good 77951 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk11_2520 : Span 11 2520 2648 := by
  apply block (n := 128) (bits := 0xac000d000f400070001c001100034000b002d400070001c008b002b4320900034009d0001c00070002c001d0005c001f0004400830001c00970004c000d002cc000b003a400070007c006b0163c006d0007400070001c00110002c003d000bc00170001c00070001c00b50007400000010c000b0001c000d0012400530004403370001c00070001c000d0002c001f0004c00070001c00c70037c00250029c000d0001c00070001c002900184001d001b4000d0001c00070000000130002c002b000ac00070001c00170004400350003400070001c000b19084000d0079c00590001c00070004c0025000a4000d0002c00110001c010f0028c00000005c000d0001c00070001c000b0003400650069400130001c000700044001f000340049) (extra := [76091, 76961, 77951])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row76091
    · exact row76961
    · exact row77951
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row79481 : Good 79481 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row81131 : Good 81131 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row82421 : Good 82421 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_2648 : Span 11 2648 2776 := by
  apply block (n := 128) (bits := 0x22c003d0004c000b0011c0007003ec0035000f400250005c007f0001c004f0002c003d0007c00530001c00070020c0013002b400c7000ec000b0001c002900000002f0003400110001c00070001c00e50002c00710003400670001c0007000ac000d0010c0065000940007000440059005ec000d00bd400070001c00070005c00610002c00130007400070001c029500034001100b14001f0001c000b0045400000003400670001c0007000bc000d0004c00170002c00070001c00250041c002b00094001f0001c000700034000b0013c00710040400bf0001c00130007c00110014c000d0002c00070001c000d0012400610003400290001c00430013c000b00034001100034000700074219500094000d2b054002f0001c001700000002b) (extra := [79481, 81131, 82421])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row79481
    · exact row81131
    · exact row82421
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row83591 : Good 83591 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row84731 : Good 84731 :=
  row_sound (cs := [[61], [61], [337], [61], [397], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row86531 : Good 86531 :=
  row_sound (cs := [[41], [41], [421], [41], [397], [41]]) (by decide) (by decide +kernel)

theorem blk11_2776 : Span 11 2776 2904 := by
  apply block (n := 128) (bits := 0x1c000700034004f00094000d0004400070001c001f0002c0025001fc00070001c00490004c00830003400000001c00070001c000d0102403e50009400070001c00350019c000d0002c0101000ec00070003427550010c001100044002b0001c000b0003466f50005c000d0001c00070001c001f001c400e90002c00070001c00110004404b10031400470003400070019c000b00094000d000f400170001c001f00074001300044000d0002c00070001c00000003400e3000d400d30001c000700a0c000b00034001d0001c00070004c003b0043c00ad0003400070001c000700094000d0007c00250022400070001c009700044000b000bc00130001c0061000340017001b400000001c00070002c004f002d400ef0031c00110001c000d) (extra := [83591, 84731, 86531])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row83591
    · exact row84731
    · exact row86531
  · decide +kernel

theorem blk11_2904 : Span 11 2904 3032 := by
  apply block (n := 128) (bits := 0x34c00070001c002f0022c00a30002c04270003400070001c0013003bc00170020c00110001c000b00124000d000f4000d0001c00070014c00290007400c10002c00070001c00070004401250003400950005c000700164000b000ac011b0003400250001c000700094000d0004400110002c00070001c00c7002cc001d00fc400070001c001700034000b0039400430001c00070004400710004c00b50012400070001c000d000f4001f00a940107000a4000700094003d0005c000b00074009d0001c0013000f40067000a4000d001b400070002c0089001ac002f00a84000d0001c000700094003b000d4000b0004c00070001c0b290046c004f00034001d0001c00070002c00110011c00290029c00070001c0067001c4000d000ac000b) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row93251 : Good 93251 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_3032 : Span 11 3032 3160 := by
  apply block (n := 128) (bits := 0x1fc00290002c00170001c00ad00034001100034001d001ac00070001c000b001fc00a3002d4001f0001c000d000d4036d0013c00250002c00070005c000d0007c009d0043400070001c004700634000b00394002f0007400070001c0011000a4060d0004c000d0001c00070007c0017000340000001240007000ec004900274000b0003401190001c00070010c0013018ac003d0001c00070002c0053005d4000d0005c00350001c0011003a4005900184000b0001c00070004c002900034009500224003d0001c00070002c03130004400430001c000700074000d01384001f00094000b0001c00070011c000d0022c00970001c000700034006d0002c003b0019c00070001c006b0005c00c50004c001f0001c0007000a4001d00044007f) (extra := [93251])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row93251
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row94811 : Good 94811 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row94961 : Good 94961 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row97241 : Good 97241 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row97931 : Good 97931 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_3160 : Span 11 3160 3288 := by
  apply block (n := 128) (bits := 0x1c00130019c002500034003b0001c00070020c000b0007c00e30018400070046c007f00044000d0009400470001c001d000340000000bc000d0001c00070045400ef00034000b000f400110001c00070019c0025000ac00130009400070002c000d08a1400d30000000290001c000700044004f0007c000b0001c000700034038b0004c00f104c3400970001c00070002c0209003c400110001c00070041c002f0007c00f100034000b0001c0013002b4001d00094002b0003400070004400170002c0043000a400e50001c000700404003d0007c000d0004c00070028c00250003400110004400070001c00070004c00490002c00610031c00070001c000d0007c00130016400070001c000b00074000d00000003b000ac00070001c0000) (extra := [94811, 94961, 97241, 97931])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row94811
    · exact row94961
    · exact row97241
    · exact row97931
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row99581 : Good 99581 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row99761 : Good 99761 :=
  row_sound (cs := [[41], [41], [337], [41], [397], [41]]) (by decide) (by decide +kernel)

theorem blk11_3288 : Span 11 3288 3416 := by
  apply block (n := 128) (bits := 0x1c00070003400a700074000b0005c00070001c00070003400290031c00490010c00070002c010d00184004900094004f0001c000700044001100034000b0003400070001c003d006c4001d0004c00070001c002b0002c00c7001b4000d0004400070001c001f0003400c101424000b0001c00070005c00130003400710007c0007000bc00110002c00670007400a30001c000700164000d00224016f0001c00070004c00df000ec00170004400070001c00650003400430002c006d0022c00070001c001f002b400490000000130001c000b0009400670000000250005c00070013c000d005ec00c10002c002f0001c0007004e4001100044000d001c400070001c000b0009400350007c000d0001c0017000ac002b0049401390002c0007) (extra := [99581, 99761])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row99581
    · exact row99761
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row104381 : Good 104381 :=
  row_sound (cs := [[41], [41], [29], [41], [109], [29]]) (by decide) (by decide +kernel)

theorem blk11_3416 : Span 11 3416 3544 := by
  apply block (n := 128) (bits := 0x34000b0020c00070001c0065006c401150010c00070001c00070002c000d001c400970007400070001c00170079c00fb00254000b0001c003b0003404450028c00130001c00070001c00350002c002b000ac00250001c000d0038c00e50005c00ad000f40007003bc000d0004c001f0013c00110001c00070073d1b310002c00290001c00070007c07ed0011c010700000000d0001c000b0004400110013c00490037c00070007400430003400250002c002b0001c00f10034c000d000ec00110004c00070005c000b0034c000d000bc00070001c00070003401c9000a400bf0002c000700044001d0003400130019400070001c00c5000a4000b004dc013d0001c000700394000d0004400110019c00530001c00070004c000d002740071) (extra := [104381])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row104381
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row109451 : Good 109451 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk11_3544 : Span 11 3544 3672 := by
  apply block (n := 128) (bits := 0x14c00950007c000d0043400070001c00d30002c001100304000d0001c00070009400e5000340025001fc00070001c00290007c00000003400070001c00070007400710002c042d0005c00070001c002b002fc000d0010c00070001c000b0003400110007c000d0001c00070011c010f0003401390002c00490001c001700124001d0003401330004400070004c000b0007c02a10019400070001c004300274000d000f4010d0002c00070003400110005c002f0018400130001c005300034000b0007401250030400070001c00250029c001100044001f0001c009d009ac004f0004c00170003400070001c00610007c000b000d400070001c001100044000d00904000d0001c00070002c001300034002b003a400070001c00070007c00b5) (extra := [109451])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row109451
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row110321 : Good 110321 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row110501 : Good 110501 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row111581 : Good 111581 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_3672 : Span 11 3672 3800 := by
  apply block (n := 128) (bits := 0x1c0011000f400a30002c00590007c0007001ac000d0013c001d0009400070001c000b00fd400e90004400130001c00070003400c1000d400c70002c00070001c00070003400250010c00670009400070001c000b0004c00610007400890001c0007001c400170088c85fd0002c00070001c008b0004400a7001b400070001c001300254000b090a4000d0001c00070001c02dd000bc00290005c00110001c002500034742d0003402a50004c00070001c000d00000000b0003400070001c000700044000d0007c004f0040400070002c0025001640013003c4006d0001c001f0003400c10019c000b000ec0007002cc017b00094004f0007c00070001c000d0002c006b00000003d0001c00070004400a3000000025000f4000b0001c001d) (extra := [110321, 110501, 111581])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row110321
    · exact row110501
    · exact row111581
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row114761 : Good 114761 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row117701 : Good 117701 :=
  row_sound (cs := [[61], [61], [29], [61], [61], [29]]) (by decide) (by decide +kernel)

theorem blk11_3800 : Span 11 3800 3928 := by
  apply block (n := 128) (bits := 0x2c003d0001c000700000010f000bc000d004cc000700044000b0005c00f10004c00070001c004900904011b00034001f0002c00070001c000d0010c001100034006b0001c002900224000b0043c00170001c00070001c009d0022c001f0039400070001c000700034003500094079d0049400070004c002f00034000b062e400430001c000d002d40011000f4010f0001c00070002c000d00a54003d0018400130001c00070025c002b000ac000b0004400070001c0017006dc001f000a4000d0001c00070002c02f50004c00470001c00070001c001100034009700034000b0001c00bf00000001f0005c016f0001c00070025400130002c000d0004400290001c0007001b400e5000ac002b0001c00070001c003d0003400250031c0017) (extra := [114761, 117701])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row114761
    · exact row117701
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row118661 : Good 118661 :=
  row_sound (cs := [[56941, 71], [37], [37], [14401, 379], [37], [337]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row118691 : Good 118691 :=
  row_sound (cs := [[15761, 3], [37], [37], [601], [37], [15761, 3]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row119921 : Good 119921 :=
  row_sound (cs := [[241], [241], [1597], [101], [14389, 5], [241]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row120371 : Good 120371 :=
  row_sound (cs := [[41], [41], [29], [41], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row120431 : Good 120431 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row121001 : Good 121001 :=
  row_sound (cs := [[61], [61], [181], [61], [181], [61]]) (by decide) (by decide +kernel)

theorem blk11_3928 : Span 11 3928 4056 := by
  apply block (n := 128) (bits := 0x3400110004400070001c000d00074000b00304001300274000700194000d0007c00350039400070001c00110010c007f0000000890001c0007001b404250004c000b00314000d0001c00070007c001d00044009d002fc00070002c000000034000000034001f0001c00130005c0107001ac000b0014c00070001c008b0007c000d0000000070001c00070002c477d00074003b0004c000700094004900034001700124000b0001c002b0007c00290003403a9003bc00070031c000d0002c00130030400110001c010100544000d001b4001d0005c00070003400970038c00000000000610001c00070004400250002c001f0013c00070001c00f1004640065004f400070001c000b000a4010d000340011000340007000ec043f00184000d) (extra := [118661, 118691, 119921, 120371, 120431, 121001])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row118661
    · exact row118691
    · exact row119921
    · exact row120371
    · exact row120431
    · exact row121001
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row122471 : Good 122471 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row123551 : Good 123551 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_4056 : Span 11 4056 4184 := by
  apply block (n := 128) (bits := 0xa4000d001b4000b0004c00670001c015d0003400430018400110001c00070002c001700034075700074010f0001c00c1001fc001300034000b0001c000700044000d000ac002b000ac00590001c00610002c00350005c00650001c00070003400df0022c001100e2c000b0001c001f000340097000f4000d0012400070001c00490002c014b0003400130001c004701594000000254003d0003400070001c006b287b4000d000ac003b0001c00070013c00110002c000d000a400070005c00250003401a50009400710001c000b0003401150003400110004400070001c00130007c00000002c00a70001c001d0103c000d0019c000d0001c00070010c000b00044000d000ac002b0001c000700034002f0009400290002c00070001c0049) (extra := [122471, 123551])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row122471
    · exact row123551
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row125591 : Good 125591 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row126311 : Good 126311 :=
  row_sound (cs := [[821], [821], [2689, 5], [101], [89], [821]]) (by decide) (by decide +kernel)

theorem blk11_4184 : Span 11 4184 4312 := by
  apply block (n := 128) (bits := 0x1c00070001c0011019240017000d4008b0001c01510002c001f000f4001d0003400070001c00290004c003d00044000b0001c007f2b7440025000ec000d0005c00070007400250002c001f0030400070001c00110003400430003400610041c00070001c0095000a400130013c00470001c0017001b4000d0002c000d0004c00070001c001d000d4002f0009400e90001c000b0003403290009408a50001c000700164002b0005c00130002c00070001c000d000f400b3002d426f50007c00070001c000b0004400c50003400070001c00070004c001f003c400170002c00070001c00000009400bf001c4000d0001c0007000bc000b000340035000d400070001c001f000ac001d0003400ad0001c000700044000d005440000003c40007) (extra := [125591, 126311])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row125591
    · exact row126311
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row130841 : Good 130841 :=
  row_sound (cs := [[109], [73], [73], [101], [73], [109]]) (by decide) (by decide +kernel)

theorem blk11_4312 : Span 11 4312 4440 := by
  apply block (n := 128) (bits := 0x184002f0001c00070043c00970002c000d0009400070001c000700034001300034014b0001c00070005c01750031400530016400070001c000d0007c000d0002c0011002cc00070004c00430046c0047000ec00070001c000b002fc001700074000d0001c0007000440011000bc000d0002c000d0001c000700074006700034001f0001c00070001c000b0003400110003400070001c00070031c000d0004c001d0002c0007002b401370037c000d0000000070001c003500094000b00304000d000f400070007c0013000340049000a400650001c002f00394001100034001f0007400070001c000d0014c000b0011c00070001c00a30005c00590020c006b0004400070002c004f00034001f0087401610001c000700034015b001b4000b) (extra := [130841])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row130841
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row133781 : Good 133781 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row135671 : Good 135671 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row136541 : Good 136541 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row136811 : Good 136811 :=
  row_sound (cs := [[101], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_4440 : Span 11 4440 4568 := by
  apply block (n := 128) (bits := 0x124041b0002c00950004400070001c00000004c04270003400070001c000b04bf400290000006cd0001c00070001c001100094000d0002c001d0001c0013000ac00ad0007c00170059c0007004cc000b0003400110004400070001c00fb0057401510003400000002c00070001c000d000d4009d0012400070001c0011000a4000b0010c00d30001c00070003400430003400130014c004f0001c000700034002b0004400490028c00070001c001700274000b0019c00070001c001d0004c003d003a401010003400070002c02410007c010d0010c00070001c00290022c00250005c000b001b4000700494003b0004400110000000830001c00070002c002b00034002b0001c00070001c000d0019400250004c000b0001c00070013c000d) (extra := [133781, 135671, 136541, 136811])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row133781
    · exact row135671
    · exact row136541
    · exact row136811
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row138641 : Good 138641 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row139721 : Good 139721 :=
  row_sound (cs := [[61], [61], [109], [61], [89], [61]]) (by decide) (by decide +kernel)

theorem blk11_4568 : Span 11 4568 4696 := by
  apply block (n := 128) (bits := 0x1c00070019c00130163c00250001c000700034000b005bc0059001b400110001c000700034004f0043c00350002c00070004c001f00584001d001fc002b0001c000700044000b003040251000340007001c4001d0000000a3001fc00130001c00070005c001f00194000d001ac00070001c011500034000b0007c00490001c00e300124003d0003400290018400070002c001f00074001700034002f0001c0007000d4000d00000000b0001c00070011c00130004400110009400070001c00070002c00610010c18d90005c00070001c007100034001d0007c000b0001c000d00164000d000a405bf002d400070020c00b30002c00df0025c00530001c00170029c00110009400130001c0007004f4006d2839400e500074000d0001c001f) (extra := [138641, 139721])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row138641
    · exact row139721
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row142211 : Good 142211 :=
  row_sound (cs := [[1069], [37], [37], [101], [37], [113]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row143261 : Good 143261 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

theorem blk11_4696 : Span 11 4696 4824 := by
  apply block (n := 128) (bits := 0x9400070001c00070028c000b00034001f0001c0007003140017002d4007f0037c00430001c00130007c000d0007400610004400070001c0029000ac000b0041c00070001c006d0003401330005c018d0004c00070002c0011000340035002fc003d0001c000d003ec05a700000000b0016400070001c000d0031c00130004400170001c00250002c006700094000d0011c0007000a401250052c001f000ac000b0001c00110004c00a70003402830007400070005c00c70002c00000003400070001c00970043c000d0004400110001c0007000d4000d00094000d098a400070001c00070022c00170002c000d0022400070001c00e900034001f0004c00070001c000b03104010f00034001d0001c00070001c000d00044003b0002c0007) (extra := [142211, 143261])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row142211
    · exact row143261
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row145391 : Good 145391 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row146891 : Good 146891 :=
  row_sound (cs := [[109], [109], [109], [109], [109], [109]]) (by decide) (by decide +kernel)

theorem blk11_4824 : Span 11 4824 4952 := by
  apply block (n := 128) (bits := 0x164000b00094001d0001c00b301024006d004340043000d400070002c00d300044000d00124000d0001c0049003bc00d300034000b0005c00070001c0061001fc00d30003400110001c00070002c00530029c017b0001c00070001c00970007c000d00074000b0001c001700044003d0004c000d0019c00070001c00000002c016700034013d0001c001d0007c00350025c0011001c40007000ac000d0005c00290e474001f0001c000700094015d0002c01390001c00070003400110007c00c50038c00070001c000b00074008b0012400170001c00070001c00890004400110002c00070001c00070007c0000000340013000340007000f4000b000a400251056400070001c00070014c001d04514000d0002c00070018403350004c015d) (extra := [145391, 146891])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row145391
    · exact row146891
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row148991 : Good 148991 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row150011 : Good 150011 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row151241 : Good 151241 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk11_4952 : Span 11 4952 5080 := by
  apply block (n := 128) (bits := 0x1c0049000340043001ac00070001c00130002c02dd00034017f0046400070005c000d00094000d0025c000b0001c0107002b40011000ac002b0004c000700034007f0002c0035000d400070001c00290011c00170000000590004400070001c00670007400130007c00df0001c00e500fc400fb0002c002500034000700094001100184000d0005c00070001c000b0004c009d0007c000d0025400070010c015b00034001d0002c00070001c001f0003400000003400710001c00070001c000b000ec00b50022400070001c001100274000d000f401e70002c00070001c042d0bd34000d0004c01510001c004f00034000b00044002b000ac00070001c0000000340025000f400290001c000d07a84001300314003d000bc0007002d40065) (extra := [148991, 150011, 151241])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row148991
    · exact row150011
    · exact row151241
  · decide +kernel

theorem blk11_5080 : Span 11 5080 5208 := by
  apply block (n := 128) (bits := 0x3400070004c01990002c000d002d400070001c0115004cc052f01654000d0001c00070001c002f0025c001f0046400130001c002b000ac006b0002c00170001c0007001fc000d0004400250003400070001c000b00184000d0004c00970014c0007002fc006d0037c00950002c00110001c0007000340065000d4004f000740007003c4000b004cc003d0028c009d0001c000d00044002b000f4008b0002c00070001c00170034c004f0009400070001c008900304000b002cc00110001c00070001c0065001b4006100274000d0001c00470020c00430005c00130001c000700044001f0019c000b0003400070001c0035000ac002b00094002f0007c00070002c00e30004c000d0004400170001c014b000a4001f00f1c000b0001c0007) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row157571 : Good 157571 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row158591 : Good 158591 :=
  row_sound (cs := [[181], [73], [29], [181], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row158981 : Good 158981 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_5208 : Span 11 5208 5336 := by
  apply block (n := 128) (bits := 0x2c00e50001c0007000a401c1000f400110011c00070001c000b0007c00250041c00c10004c00070001c000d002d4002b0002c001f0001c00070025400a300164000d0001c000700614000b00274001300000000d0001c001d0005c0011005ec001f0002c0007001ac003b00184000000034002f0001c00250004c000b003ec00110004400070001c009d00574000d000ac002b0001c003d00074006100224000d0001c00070001c001100034000b0003400470001c011b0059c000000404001f0005c00070002c000d0009400830004400070001c00070007c001d000bc000b0001c00070003402a10013c00ad000ec006d0001c00110002c001300574036d0001c00070007c005901724006d00184000b0001c00070013c0043000440025) (extra := [157571, 158591, 158981])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row157571
    · exact row158591
    · exact row158981
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row162641 : Good 162641 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row163841 : Good 163841 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_5336 : Span 11 5336 5464 := by
  apply block (n := 128) (bits := 0x44000d0000000610001c000700194000b00184000d0007400130001c007100034004f00044006d0002c000700124002b0003400490003400070001c001f00304000b0004c036d001fc00070001c000d0009400a3000bc00070001c000700000000d005bc00350052c000700034001300044000b0010c00170001c000700034003b0007c00c5002b400070002c002b000ac00470003400110001c0007000940d8100034000b0003400070005c00130007c000d0007400070001c00070002c002f00584000d0020c00070001c00290003400490013c000b0001c00c7000d400170003400110001c00070001c000d0002c00250056c001d0001c00d3000f4000d0013c0119000ec00070004400430007c01250005c00970001c001300034003d) (extra := [162641, 163841])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row162641
    · exact row163841
  · decide +kernel

theorem blk11_5464 : Span 11 5464 5592 := by
  apply block (n := 128) (bits := 0x1c000700124000b005ec001d0004c000700044000d0009400530003400250001c00ad000940059000f4015d0003400070001c004900044000b0031c00070001c000700164001f01a74000d0007400070002c02390003400610019c010d0001c00170004c00e300034000b0001c00070009400470022400250046c00290001c00070002c000d0018400fb0007c00070013c013d0005c003500724000b0001c000700034001f0019c004900044000700304003d0002c022d0004c01010001c000d000f40025001ac00170001c00070007400110014c00b5000a400070001c00070025c00130002c00e50001c0007000ac002b002cc000d00044000d0001c000b004540e590045401a50001c00070004c001d0011c004f0002c00070001c0011) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row167891 : Good 167891 :=
  row_sound (cs := [[97], [37], [29], [97], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row169361 : Good 169361 :=
  row_sound (cs := [[2221, 11], [2221, 11], [337], [601], [397], [337]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row169991 : Good 169991 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk11_5592 : Span 11 5592 5720 := by
  apply block (n := 128) (bits := 0x4400130001c00070007c000d2242401990001c00070002c0013000bc00c10013c00070001c00110003400290004c000b0001c0007000f4008b0003401853cbe400070001c000d0002c001700044001f000d400070001c00130010c0095002d4000b0001c000700074017b001fc000d0001c00070001c00000002c006d0005c000d0001c002f000a4002b000ac002b0001c00070007c00250004401510003400ef0001c00e900000001d0002c00130001c00070001c00b50020c000d0049400110001c000b003c4003500464000d0064400070001c00f100034001f0002c00670001c002900044001100074002b000bc00070011c000b3e674013700254004f0001c001300184000d0031400110002c000700034000001bf40017000940007) (extra := [167891, 169361, 169991])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row167891
    · exact row169361
    · exact row169991
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row172871 : Good 172871 :=
  row_sound (cs := [[101], [101], [29], [101], [541], [29]]) (by decide) (by decide +kernel)

theorem blk11_5720 : Span 11 5720 5848 := by
  apply block (n := 128) (bits := 0x5c000d001c4000d0001c00350002c00250007c00110009400070001c017f0022c001300034000b0001c000700194006702b640017000a4000700044011b0002c000d000f400070001c00070004c007f004e4000d0001c00070001c01750003400110009400070001c00250027400c50002d6d8d0001c00070025c000d0031c010f0007400070001c000b000ac000d006dc0029003ec00070003400170007cdbad0002c00d30001c009d0003400110045400830001c000700404000b000940000004cc001d0001c00070007c00130005c002f0002c00070001c00a7002b4014b0004c001f0001c0007000ac000b000a4000d0001c00070004c001100124063d001c400170001c01610009406f10003400250001c00070019c000d6a024000b) (extra := [172871])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row172871
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row175601 : Good 175601 :=
  row_sound (cs := [[41], [41], [109], [41], [109], [41]]) (by decide) (by decide +kernel)

theorem blk11_5848 : Span 11 5848 5976 := by
  apply block (n := 128) (bits := 0x1c000d0002c008b0059c00070001c00070025c00470004c08690007400070003400a3000ac002b0004400070001c004900034001f0002c00890001c00070010c001300094009700034002f0001c000b0005c035b000ec00c70003400070001c001f001ac00590002c01250001c0007001b400df00044000d005740007004dc000b0029c0017000ac00070001c00530009401190003400130002c000700074000d0550400710007c00070001c0007002d4000b000bc00610005c00070001c001f00044000d003bc00070001c000700034006d001240043003a400070001c001d00034000b000ac00110001c000d00184000d00accd4590001c00070002c018d0019400670007c00b50001c000700044001100000000b0004c00070001c002f) (extra := [175601])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row175601
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row181061 : Good 181061 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_5976 : Span 11 5976 6104 := by
  apply block (n := 128) (bits := 0x46c00070001c00170003400130012400250001c000b0004400c100034010f0001c00070007c009d0022c00a70002c00070001c004f0004c000d0005c00110001c00070001c000b001c4000d000a401330001c007f00034031d0019400250002c000700044001100034001f000ec00170001c000d005ec000b0056c01a50001c00070001c002b000ac00110004c00070001c006b0011c002f00000000d0001c00070005c008300454000b00124000d0001c00070187c00130007400b30016400070002c0061001c400430003400070001c0007000440011000f4000b0001c00070004c002b000ac000d000a400070001c003b0002c001f000f4001d000440007000bc00250003402bd0005c000b0001c00070013c01c90003400430001c0007) (extra := [181061])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row181061
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row186071 : Good 186071 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_6104 : Span 11 6104 6232 := by
  apply block (n := 128) (bits := 0x4c01370004400070038c000b00124001d0025c00070001c00b500034004f005fc002b0002c0007000d400110007c0025001b4000d0001c0007000f4000b0025400000001c0007002cc00650016400d30003400070001c001700464000d0031c00d30001c0007001840043000f4000b002d4001f0001c0011000bc003d003940013000ac00070002c00250003400a300094001d0001c0065000a400c700044000b0013c00070001c000d0004c000d005bc00070001c00070002c00430037c0017001ac0007000340185004e418fd0013c000b0001c00130019c026500094000d0068c00070001c00710002c00ef0003401390001c003d0066400f100034001f0003400070001c003b003c400e90022c00110001c001d000d400f10002c000d) (extra := [186071])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row186071
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row187211 : Good 187211 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row189011 : Good 189011 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_6232 : Span 11 6232 6360 := by
  apply block (n := 128) (bits := 0x1ac000b0043400290009400070005c009500034003b0010c00110001c00070004c002b0003441150019c00070001c000d0013c000b0007c00070001c010f00044001700394001d0014c00070002c01510045400490011c007f0001c00250013c0049000a4000b0001c000700074000d002fc01150004c01150001c001f0002c002b000ac000000034000700044063d0073c000d0007c000b0001c0007004540013002d4000d003040007003ec001d0002c00110040400070001c0007001b40029000340067000bc00070004c00ad0073c00350019400070001c00070005c000d0002c002b0001c00070001c02c500074006b0029c00130001c000b000340011000340025002740007001c400000003400170002c00070001c000d000a4003b) (extra := [187211, 189011])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row187211
    · exact row189011
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row194471 : Good 194471 :=
  row_sound (cs := [[41], [41], [29], [41], [397], [29]]) (by decide) (by decide +kernel)

theorem blk11_6360 : Span 11 6360 6488 := by
  apply block (n := 128) (bits := 0x1c00070007400110010c00000003400070002c0013004f400610013c002b0001c011924034018500694000b0004400070012400590011c0049001fc00070001c00070002c001d0003400e30001c00070001c00110028c001f001fc000b0001c0067012c4000d002b400130001c0007004e401610002c000d0004400070001c017b00034001f000740025000d400070020c00170004c003d0160400a70001c000d0022c000d0002c002f0001c0007000ec000d0034c02f50003400e50001c000b002d4009d00044001d0007c00070001c01c90b58400250002c000d0001c002b000ac011b00034006d0004c00070001c000b0018400b30003400170001c00070041c0035000d400df0002c00070001c001f00044000d0022c00070001c0007) (extra := [194471])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row194471
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row195131 : Good 195131 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row195341 : Good 195341 :=
  row_sound (cs := [[313], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row198461 : Good 198461 :=
  row_sound (cs := [[41], [41], [29], [41], [89], [29]]) (by decide) (by decide +kernel)

theorem blk11_6488 : Span 11 6488 6616 := by
  apply block (n := 128) (bits := 0x1f0001c00a30002c003d0096400490001c00070011c00ef00044002900074000b0001c000d04d74000d003c4001f0037c00070001c000d0002c007f0031c00110001c00350005c00b50010c00710001c0007000940053017ec007f0004c000d0001c01b70004400650002c01150001c00070001c067f000a400170003400070001c000b010240013000bc00110001c0007000f400970019c000d0002c00070001c0007004dc00250063400490005c000700044000b00034001f000d401990001c008b000ec001d00034006d0002c00070007c000d0010c0011000ac00130001c00170019c000b00000001f0001c000700034002f0003400000009400070001c00bf0003400890004c000d0001c00070014c000d0005c000b00034003d) (extra := [195131, 195341, 198461])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row195131
    · exact row195341
    · exact row198461
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row198701 : Good 198701 :=
  row_sound (cs := [[61], [61], [281], [61], [89], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row199811 : Good 199811 :=
  row_sound (cs := [[157], [157], [157], [157], [157], [157]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row200381 : Good 200381 :=
  row_sound (cs := [[34361, 3], [34361, 3], [113], [101], [89], [113]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row200591 : Good 200591 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row201281 : Good 201281 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_6616 : Span 11 6616 6744 := by
  apply block (n := 128) (bits := 0x2c00530003401b10001c001f0069400b300964001d0001c00070016400a300074000d0007c00070001c00070003400110002c000d0001c000700074006100034009d00034004f0001c000b0000000e50007c00130004400070001c000d001fc000d0002c00170001c000700184002f001c4004f002fc000700034000b0004c00000020c00290001c01330038c006b00000003d0002c00070005c000d0009402e30004400610001c00130022c000b0007c003d00034000700544000000074000d0028c018d0001c00110010c001700094000d0004c0007000bc002b0007c000b000a400590001c00070003400110003401070022400070002c000d000a400130005c00070001c010d0007c000d00000000b0001c00070057400d30010c000d) (extra := [198701, 199811, 200381, 200591, 201281])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row198701
    · exact row199811
    · exact row200381
    · exact row200591
    · exact row201281
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row203381 : Good 203381 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row204371 : Good 204371 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row205391 : Good 205391 :=
  row_sound (cs := [[3121, 7], [3121, 7], [3529, 5], [3121, 7], [89], [281]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row206021 : Good 206021 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk11_6744 : Span 11 6744 6872 := by
  apply block (n := 128) (bits := 0x34004f0003428210000000070001c000b001b4001d000ac01150005c00070001c006702d74003d0002c01370001c0097000d40029000f40000000340007003bc000b00044000d0004c00070001c0017000bc000d00074000d0002c00070034c007f00034010d0014c00110001c003b0034c000b00034002b0001c00070001c000d0005c0000003a400070001c000700044000d00394001d0001c00070004c001f00094000b001b400350001c013d0003400610013c00110058400070002c003d003ec02410031400130001c000d00000000d00094000b0007400070004400890013c00650007c00070001c00290002c02f50004c00250001c00070031c001f00124001100044000b0001c00a70010c01390003401bb0011c00070001c0013) (extra := [203381, 204371, 205391, 206021])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row203381
    · exact row204371
    · exact row205391
    · exact row206021
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row207341 : Good 207341 :=
  row_sound (cs := [[61], [61], [109], [61], [109], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row208001 : Good 208001 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk11_6872 : Span 11 6872 7000 := by
  apply block (n := 128) (bits := 0xec00070005c000b0004400110003400070001c002b004cc000d00094001f0002c0007005fc07570009400c500124001d0001c002f00034000b001240013000a400070068c015d00034001f012a400070001c000d0018400110019c00c70001c00070007c000d0004c000b0005c00070001c009500094002b0022c00b50004400070002c003b0066400a300394000d0001c00130000001e700034000b000bc00070001c0011005d4001f0003400070001c001d0002c000d0117400430004c00070001c01b100000000d00044000b0001c00070005c002b0012400350001c00070041c009d0002c001300434006b0001c00110007401a5000a40025005bc00070010c000d0046c0017000ec00070001c00070004c000d0002c010f000940007) (extra := [207341, 208001])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row207341
    · exact row208001
  · decide +kernel

theorem blk11_7000 : Span 11 7000 7128 := by
  apply block (n := 128) (bits := 0x13c000d002d400070007400490007c002b000ac000d0001c0007000d40035000440017004f400070001c006b0013c000b0003400070001c00470028c01250007c003d0025400070002c001d001b4000d00394015b0001c000700164001300874000b0001c0007001b40139000340083003c4002b0001c00530002c014b00034002f0001c00070004c000d00074000d004e4000b0001c00070007c00250030400a30001c00070003400490002c01010012400130001c00890004400e90005c000d0001c00070037c006d000f4001d0003401190001c00710011c003d0002c00110003400070001c0025000bc000d0009400170001c000b0007c00e5001b4000d0001c0007000440013006dc00350002c00070001c000700c4c1d21000340029) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row216551 : Good 216551 :=
  row_sound (cs := [[2221, 11], [109], [29], [101], [109], [29]]) (by decide) (by decide +kernel)

theorem blk11_7128 : Span 11 7128 7256 := by
  apply block (n := 128) (bits := 0x4144016f0029c00610034c00070002c000d000ac00950007c00470001c000700194005300074000b0001c000700034001f001b400110064400070001c00070002c022d008ec000d0022c00070001c00350004c0000000a4000b0001c0007000f4009d000bc001d0003400070073c00250002c00170007c00070001c00130019c00110022c000d0012400070001c001f006ec006d0010c017b0001c004f0027400430002c00110004400070001c000d0031400290003400650001c000b058f4000d0009400df000d400070019c0011004dc00130002c00070001c001700034abf10018401150010c00070001c000b0003400110004400070001c000d0004c01610007c001d0002c000700454000d0005c0089002b400250001c001100094000b) (extra := [216551])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row216551
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row219911 : Good 219911 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk11_7256 : Span 11 7256 7384 := by
  apply block (n := 128) (bits := 0x1c00070002c000d000d4000d000ac00070001c00c500034014b0004c000b0001c001100574017f00034004f0001c00070001c000d0002c001f0003400c70001c0025000ec000d00044007f0018400070001c0133002d4004f0007400170001c002900034001f0002c007f0054400070004c00250003400000031c00070001c000b003c4004f0014c006b003bc00070005c00f100044001f0002c00130001c0007006940e5d0028c000d004040007000bc000b0025c006700044000d0001c01750007400170004c003b0002c0007000ac002b00034003d0003400070001c000700044000b000f400250001c0007003a4001300194000d0005c00070001c000700034001d002d400110007c00070001c00df00034000b0034c00290001c0007) (extra := [219911])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row219911
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row224951 : Good 224951 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

theorem blk11_7384 : Span 11 7384 7512 := by
  apply block (n := 128) (bits := 0x19400e90001c000d000ac002b0009400110005c00070022c001d0027400000003400070001c0007000bc016f0002c000d0014c00070004400110004c007100074000d0001c000b002b402230019401190001c00070001c009d0007400110002c01c10001c001300094003d000a400d30001c00070001c000b0005c000d002fc00970001c00b30007c018d001fc01b70002c00070001c049300034001d0003400070001c00070056c000b0003400170043400070001c000d001ac00130028c00070001c00070013c00290010c001f00044000700034010f00034000b00074003b0001c00070004c006d0059c00530001c00070002c001100044001f000bc00070001c000700254002500494000b0003400070007c00170043c004700044001d) (extra := [224951])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row224951
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row225431 : Good 225431 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row227081 : Good 227081 :=
  row_sound (cs := [[181], [181], [29], [181], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row228581 : Good 228581 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_7512 : Span 11 7512 7640 := by
  apply block (n := 128) (bits := 0x44000d0004c00c10001c000b001240191002cc000d0001c0007000a4006d0003400e50002c00430001c000700000001300034001d0001c000700094000b0019c0025032e400070001c00110025c000d004cc00830002c0007000340745001c401190005c00890001c002b000d4000b0004404090007400070001c000d001b400970013c00130001c00650019c00250007c002900034000700314059500000000b005ec00070001c01010012406a30004c000d003c400070002c0283000440011004cc00070001c00070005c002b00034000b000a4000700184001300074002f0009400110001c006b0002c000d0007c00590001c00070007400470022c0017000f4000b0001c00070003400110010c011b001b400070001c00000002c001d) (extra := [225431, 227081, 228581])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row225431
    · exact row227081
    · exact row228581
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row229841 : Good 229841 :=
  row_sound (cs := [[41], [41], [11941, 7], [41], [397], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row232571 : Good 232571 :=
  row_sound (cs := [[101], [101], [337], [101], [397], [101]]) (by decide) (by decide +kernel)

theorem blk11_7640 : Span 11 7640 7768 := by
  apply block (n := 128) (bits := 0x1c000b000ac002b0003400070001c00070004400250066400170002c00070028c00000004c0029005fc00070001c0007004f4000b003a4000d0011c00070013c005300184020b001b4014b0001c001300224001f00034002f0001c000700044002500164000b000ac00070001c0007001fc000d000f400670004c00070002c0017000a40011000ec00490001c000700034010d000f4000b0007c0007000d400350003400130025400070001c000d0002c01070005c01250001c00070001c000d000bc006700194000b0001c00070004c00110034c0151005d400070001c001f0002c015d00184000d0001c01c900000004f0003400430004400070014c003d0009400ad0003400250001c003b000f400bf0002c0035001ac00070005c0011) (extra := [229841, 232571])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row229841
    · exact row232571
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row236471 : Good 236471 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

theorem blk11_7768 : Span 11 7768 7896 := by
  apply block (n := 128) (bits := 0x440007000ac002b000f400430063400590001c00670003400130011c00000019400070001c001100074000b0009400070001c000d0005c011b000bc00890001c00070002c008300f9400110004400070001c0007001ac003500124000b0001c00070001c002b002d4001700634000d0001c00110002c009500034009d0001c0007002fc001d00094006100034000b0001c003d00304000d0004400110005c00070007c002f0002c000d00074004f0001c00e30003400650027400470001c00070001c001300034002b0022c00070001c00170046c00f10002c00250001c00070001c000d00044001f000a4001d0001c000b0010c000d004dc015b0019c00070003400650005c00e50002c00110001c00070003401af002540013000f40007) (extra := [236471])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row236471
  · decide +kernel

theorem blk11_7896 : Span 11 7896 8024 := by
  apply block (n := 128) (bits := 0x34001d0001c00070002c00c50004c00350003400110001c0007003c4002f0005c000b00394000700224000d00184000d0012400070001c00130002c00290020c000d00074000700254005900034016f0014c000b0001c00070009400650003400110004c000700164000d0002c000d0072400070001c009d0054401150077c01150031400070003400350028c0013000f4010f0001c0007000a400470002c003d0041c00070001c02410007c00110003400070001c000b0004c001700034017500034000700074094d01f24000d0002c00070001c00070007c004300124000d0001c00070029c000b00034008b0005c001f0001c00290004c00110003401330002c00070025c001d0007c00530004c00070001c000766164000b0013c001f) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row241361 : Good 241361 :=
  row_sound (cs := [[421], [73], [73], [101], [73], [281]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row242201 : Good 242201 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_8024 : Span 11 8024 8152 := by
  apply block (n := 128) (bits := 0x2c00110004400290005c00070003400490003400890074c000b0001c001d00034580d000f4004f0004400070004c000d0002c00250027400830001c001700124001f000d4003b0003400070001c001100044000d0007c00130001c000700074002b0002c000d0001c00070001c001f0005c006100044007f0001c000b0034c00250003400670010c00070001c00a70034d55b90002c011b0001c0011000f4000d0028c0017006ec00070001c000b00000000d0007c00530001c003500034005900044002b0002c0007000ec001f0003400970009400070001c000d00184000b000740049001c400070001c000d0000001750038c00070001c001f006c400ef000a400130001c000700644001700044000b0007c000d0001c01850011c0043) (extra := [241361, 242201])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row241361
    · exact row242201
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row245321 : Good 245321 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk11_8152 : Span 11 8152 8280 := by
  apply block (n := 128) (bits := 0x1c0007003bc00250003400130001c00070001c00e300044001f0003400070001c001301d54000d0002c03550001c00070007c00430029c001d0004400110001c000b0003400df00184001f0004c00070001c002500034010d0002c003b0001c000d00044000d0013c00970001c00070043c000b000d400130007400070001c0061000340049002fc00110002c00070030401070013c000d002d4000d0001c00070004c000b000940305006bc000700044010f00a0c002f00034001d0001c002b0005c000d0022400250001c00070001c009700044000b0004400070001c0007000ec006b00000000d0001c00070002c00b50003400170004c00250001c01990079c001f00034000b0001c00070001c000d000f4000d0016400df0001c00c7) (extra := [245321])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row245321
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row249311 : Good 249311 :=
  row_sound (cs := [[181], [37], [29], [181], [37], [29]]) (by decide) (by decide +kernel)

theorem blk11_8280 : Span 11 8280 8337 := by
  apply block (n := 57) (bits := 0x70001c0007000d4000d0005c001f0001c00070002c01b7005ec0029000ac00070001c00110007c003d00a84000b004e4000700734001d000f400000011c00170001c00d30002c00110004400130003400070001c0067000ec000d00074000b0001c002f003ec004900254000d0001c00070005c009d0002c00f1000ac002b) (extra := [249311])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row249311
  · decide +kernel

theorem span11 : Span 11 88 8337 :=
  (join (join (join (join (join (join blk11_88 blk11_216) (join blk11_344 blk11_472)) (join (join blk11_600 blk11_728) (join blk11_856 blk11_984))) (join (join (join blk11_1112 blk11_1240) (join blk11_1368 blk11_1496)) (join (join blk11_1624 blk11_1752) (join blk11_1880 blk11_2008)))) (join (join (join (join blk11_2136 blk11_2264) (join blk11_2392 blk11_2520)) (join (join blk11_2648 blk11_2776) (join blk11_2904 blk11_3032))) (join (join (join blk11_3160 blk11_3288) (join blk11_3416 blk11_3544)) (join (join blk11_3672 blk11_3800) (join blk11_3928 blk11_4056))))) (join (join (join (join (join blk11_4184 blk11_4312) (join blk11_4440 blk11_4568)) (join (join blk11_4696 blk11_4824) (join blk11_4952 blk11_5080))) (join (join (join blk11_5208 blk11_5336) (join blk11_5464 blk11_5592)) (join (join blk11_5720 blk11_5848) (join blk11_5976 blk11_6104)))) (join (join (join (join blk11_6232 blk11_6360) (join blk11_6488 blk11_6616)) (join (join blk11_6744 blk11_6872) (join blk11_7000 blk11_7128))) (join (join (join blk11_7256 blk11_7384) (join blk11_7512 blk11_7640)) (join (join blk11_7768 blk11_7896) (join blk11_8024 (join blk11_8152 blk11_8280)))))))

theorem blk13_87 : Span 13 87 215 := by
  apply block (n := 128) (bits := 0x1c00130010c0025000ec003d0003400070002c0025000140011000f400070001c001f0103c008b0011c000b0004c00070005c00050007400050007c00070001c00070002c00610003400050001c0007000d4000d0010c001300034000b0001c002500014000d0007c00050001c00070001c00050002c001d01bc400070001c000700034003d000a400050004400070001c0005000f400050005c00070001c000d00014003d0002c002f0001c00070001c00110009400610007400070001c000b0039400050007c00350001c00070001c00c10001403c70002c000d0001c00070001400290003400f10001c00070001c000b0007c000500034001d0001c00110005c00130054400250002c00070001c0005000bc000d0001400070001c002b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_215 : Span 13 215 343 := by
  apply block (n := 128) (bits := 0x1400070001c00110002c00350022c001d0013c00070001c003d0005c0005000ec000b0001c000d000f4001f0004400050001c0007000a400590002c00050013c00070001c00070010c006d0004c00170007400070001c001f000ac002b00014000d0001c00070001400050002c018d0007c00070001c00130004400050003400070001c000b00094000d000bc00530001c00070001c004f0010c000d0002c00110001c003b00034004700014000d0001c00070001c000b00034002b000ac00070001c004f0004400050003400130002c000700074000d00d6c0025004cc00430001c000700014000b0005c0011000a4000700034002f0004c00350007c00070001c000700034000500124011b0001c000700044001d00124000b000ac0017) (extra := [])
  · simp
  · decide +kernel

theorem blk13_343 : Span 13 343 471 := by
  apply block (n := 128) (bits := 0x2c01150003400250001c000700094000d00014006d0004c0007000440005007cc000d00014003d0001c001d0003400610002c001f000ec00070010c00350003400110012400070001c000b0007c01150003400250001c000700094000d00014001f0002c00070001c00070004c002f0001400050001c000700034000b00014004f0001400070001c004700034001100164001f0002c00070001c00b5000a400170003400070001c000700c4c000b000f40005000340007000ac003b00274001f0004c00070001c0007001940005018ac000d0005c0007000bc001100034000b0012400070001c0049016cc00130003402650014c00070002c0029018ac00e50004400070001c001700184000d00014000b0001c00070004c002b000ac000d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_471 : Span 13 471 599 := by
  apply block (n := 128) (bits := 0x34009d0007407090004400130001c000b000340049001fc00670012400070016400170019400250002c00070001c001100014003d0004c0005000340007001b4000b000f4001d0001400070001c0007000bc002b00044000d0002c00070001c00130003405fb0019c00470001c003500014000b0003402830001c00070001c00250007c00a30007400170001c000700014000d00014006b0001c00070014c006d00044000b010fc00290001c00070003400050019c00130001c00070002c00490003400430012400110001c000d0046c003b00094000b0001c00070001c000d0004c0005000d400590001c00710002c001700014000d0001c00070001c03010019c0005000a4000b0001c00130007c0469000340011000ac00070001c00c7) (extra := [])
  · simp
  · decide +kernel

theorem blk13_599 : Span 13 599 727 := by
  apply block (n := 128) (bits := 0x4c00070019c000b001b400170003400710001c00070034c000d0001400110002c00070001c004f000d400130007c00070001c002f00034000b0027400050005c000700044001f0014c00470009400070001c000d0004c00290009400050001c0007000ec000d00224000b0004c00070001c001700014005900014000d0001c00070002c00050001400e50007c000d0001c0007002d4004900034000b000bc000700074001f0005c00050003400070001c00070002c00110007c00610001c00070001c0259001ac000d000f4000b0001c001f0003400130013c00170004400070001c001d0002c003b0011c00670001c00070009400050003400250001c00070004c000d00014002f0001400070001c0029000ac002b0002c00050001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_727 : Span 13 727 855 := by
  apply block (n := 128) (bits := 0x1b4000d001ac00070007c00110001400050010c000d0001c0007001fc00b50004c001f0001c00070005c004700094000b0003400070001c0095000740067000f400050001c00070002c00130025c000d000ac00890001c0011000d40017000f4000b000a400070013c00050003400490001400070001c00070002c001d00044002f0001c00070001c000d0001404450005c000b0001c000700014000d0019400130001c00070003400430002c0053000ac002b0001c00070003402c50007400290001c00070001c003d0004400250016400350001c0007000f4001f0002c00830003400070001c003d000bc000d0010c00110001c000b0005c00430097c000d0018400070001c001f0003400490002c00070001c000700044004f00034008b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_855 : Span 13 855 983 := by
  apply block (n := 128) (bits := 0x9403550010c008b0025400070002c000d0005c00130001400970001c007f00044000d0013c000b0001c000700034000501744006b0001400070001c00070002c00050001400110001c000700094002b000ac007100074000b0001c003d001640005000bc02410003400070004400290002c000d0019c00070001c000700014000500014000d0001c0007000d40005000ec00110004c001d0001c00430007c00250002c00610001c00070011c0017000ac002b0003400070001c000b00014000d0019c00050001c0007000a4002f00014000d0002c004f0001c00650003400110005c001f000f400070004c000b0003400490009400070001c000d0007c00c70001400350002c00070001c000d000ac002b0014c00130001c001d001fc000b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_983 : Span 13 983 1111 := by
  apply block (n := 128) (bits := 0x1c00530002c00050004c000d0004400070001c00ad0003400250007c000b0001c003b0012400250003400890001c00070001c00110002c00050003400070001c000700014000d0004c002b000ac00070001c0005001b4000d0004400070001c001f00034004f0002c003d0001c0007000740025001c401c9000a400070001c000b006c400050001400130011c00070001c004f0039400170002c009d0001c0007014bc000500044000d0001c0007000bc000b0004c00590028c000d0001c00070012401150009400490002c00070001c00830007c00290003400070001c001300014000b000140005001b400070001c018d00044000d0001400070001c00170029c003d0007c000d0004c0007000ac002b00034000b0019400110001c00a3) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1111 : Span 13 1111 1239 := by
  apply block (n := 128) (bits := 0xd400070001c000d00074001f0001400050001c0007002240017000140061001b400110001c00070004c06a30002c000d0001c00070001c003b0010c001f00094000d0001c000b00044001d0005c004f0001c00070001c00050027400050002c00070001c00070014c001f0011c00110019400070001c000b01b34000d0004c00170001c00290003401a50007400b30002c00070004400710003400050001400070001c0007002d4000b000ac002b0007c00070005c000d000140011000ec00070001c00070010c000d0020c001d0028c000700034072700014000b0007c00070001c00070019c0017000140025000d400070002c001f001840095000bc00130001c00070025c0011000ac000b0003400070001c006d0010c000d0005c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1239 : Span 13 1239 1367 := by
  apply block (n := 128) (bits := 0x7c000d001fc00070001c000b0003400110014c00c10001c0007002cc00130003400430002c00070001c00070007c00b5000d400290004400070001c000b000140005001fc00070001c006d0011c003b0029c00050002c000700034001100014000500184001d0001c001700094000b001240013000bc00070001c0005005ec00a300044003d0001c00070007c0005000a400050003400070001c00610004c000b0001400070001c0011000ac006500014000d0001c00070002c008b0013c0025001ac00830001c001300254005300034000b000ec00070001c000d00014002f0003400070001c001d0002c000d0001400050004c00070001c000500c04001f00014000b0001c0007000340025000f401390009400070001c00250002c0013) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1367 : Span 13 1367 1495 := by
  apply block (n := 128) (bits := 0x1ac000b0088c0065000f400070001c00070004c00430063400bf0002c00070005c006700044007f0001400070001c00070028c000b0007c000d0001c000700074004900034002b0012400110001c000700014001700034002f0001c00070001c000d000d4000b0004c00ad0001c006700044000d001b400530013c00070002c001d000f4000d0005c00070001c00070003400130007c000b0001c00070025c00050022c002b000ac00610001c000d0002c000500cac00430001c000700044000d00074000500014000b0001c00470001400970004c000d0001c00070001c00250002c001100094000d0001c00490005c006b000340059000a400070010c004f00014001d00034001f0001c000700014000d0002c00050001c0007000f40005) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1495 : Span 13 1495 1623 := by
  apply block (n := 128) (bits := 0x1c0007002b400130005c000d0011c00070001c006100034001d005d400350012400070001c001f001fc000b00014006b0001c000d0013c0011000bc00170007c00070002c000d001fc00290018400070001c00070172c004300074000b0004400070001c00250034c009700254000d0001c00070002c00c50034c003b0001c00070001c00110004c008b00034000b0001c0007000d4000d00014001d0001c00070030400170002c000d0004400470001c001300034008300094000d0001c00070001c00490003400b30007c00070001c001100014015d0002c00050004c00070001c000d00014004f0192400070001c000b0019c000d000440005001c40007000340029000ac00130002c00170001c001f00034004f0052c00a70001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1623 : Span 13 1623 1751 := by
  apply block (n := 128) (bits := 0x44001f0001c00070002c007f000ec00c10003400590001c00070007c002f001c4000b000f400070001c007f00014000d00094001d0001c00250002c009500094002b0001c00070007c00430003400350004c000b0001c00070005c0005001ac00b50001c00070001c000d0002c00050022c00110001c00070027400130001400650001c000700034017b0009400170010c003b0001c00070004400490002c002b000ac00070004c0005002fc003d0020c00290001c000b002d4001f000f40011000340007000d40005001b4000d0002c00130001c000700094052900164000d0010c000700044000b00034001f00014002f0001c00170007400890003400050002c00070001c000d006640011000a400070001c0007000ec000b000140071) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1751 : Span 13 1751 1879 := by
  apply block (n := 128) (bits := 0x2c0097000a40005000d4000700034001700094001100014000b0001c00bf00034003d000ec00050001c0007001fc00670002c004f0003400070001c0043000ac00710005c00130003400070001c001d0007c000d01834008b0001c00c70009400110002c000d0001c00070016400470004c00490027400170001c000b0007c00350003400050004400070001c006b00074008b0002c001f0001c00130038c000d000ac00050001c00070005c000b0004c00250028c00070001c003d0003400ad0001400df0002c00070001c00d300034001d0004400070001c000d0007c000b0001400050022400070001c00530043c001300014006d0001c0011003140025000ac000d0009400070001c00250011c000b0005c000d0001c00290004c0049) (extra := [])
  · simp
  · decide +kernel

theorem blk13_1879 : Span 13 1879 2007 := by
  apply block (n := 128) (bits := 0x1c00110022c00050003400610001c00070029c001f00194000500034004f0001c00070034c000d0002c006d0005c000700094009d0034c000d0004c002b0001c000b000340005000140049000bc00070001c052f0003400050002c00070001c000d001c400130019c001d000a400070001c000b0004401f30022c00070001c00e90001400250007c000d0002c00070004c00050005c0053005bc000d0001c001f0020c000b0003400050007400070001c00350019c002f0003400130001c003b0004400590010c00170001c00070013c008900014000b0009400070001c00070003401390004c00110001c00070002c00050003400490001400650001c002b000ac00b300034000b002d4000700044000d0007c00050010c00070001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2007 : Span 13 2007 2135 := by
  apply block (n := 128) (bits := 0x694001d0001c000b0001400c100014000d0001c0007000440061000a4001f0002c000d0001c008b001240005003940013001fc00070001c000b000ac00110003400530001c0007000140017000f400050002c0007001b400250004c000d0009400070001c000700034000b000d4000d0001c00070001c002900034001f0005c00070001c00130001400110013c0005002cc00070001c000d000bc000b000ac00670001c000700014001f0009400050004400070002c006d0010c00970022400070001c00ef00074000500014000b0011c0007000a400110001400130031c00e30001c00350002c0005001b4006b0003400070001c00f100094000d00044000b0001c002f0004c001d0010c000d0037c00070001c00050002c0017001640007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2135 : Span 13 2135 2263 := by
  apply block (n := 128) (bits := 0x3400050004400070001c00070022c0047000bc00430002c0007002d4000d001b400bf0004c001f0001c00110028c000b0009400170001c00070003400c70007c0005009dc00070001c000700034001300044001f0001c0007000f4000500074000b0003400070001c00070007c00050001400b50003400070002c002f00094006d000a400070001c00d3003ec000500194000b0020c0007000ac001700044001d0001400130001c00890002c000500034001f003a400070001c009700014000500034000b0001c00070007c000d0004c00250001c00070019c00a70002c002900074003d0001c000700034003b0025c00430001c00070007c00130003400050001400170001c000d005d4008b0002c00110027400070001c000d001ac0025) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2263 : Span 13 2263 2391 := by
  apply block (n := 128) (bits := 0x1c00610013c00430001400070001c00070001400050007c000d0001c00070001c05ad00034000b0019c00070001c001f000a4002b00034001d0016400070002c000d0004c00050003400c50001c00070005c000d001fc000b001ac0007000bc0005000140011000f400e50001c00130002c00050007c003d000740007000ec00050029c00170025c000b0001c000d0011c000500224002b0004c00070010c00950002c00250073c00070001c0007002b4001100014004f0005c00070001c016f00404001300014000d0001c0065000d4009d0002c065b000440007001840005000f400430003400a30001c000b0004c003d0022c002b0009400070007400110007c000d0002c00f10001c005300034006700124000d0001c00070001c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2391 : Span 13 2391 2519 := by
  apply block (n := 128) (bits := 0x1c00070002c0011003c4001f0004c003b0001c000d0022c007f00014000b0001c0007000940065009ac00a70004400070001c002b0002c00130005c00290001c00070001c00490018400ad00124000b0001c001100014007f0003400050001c00070004c001f0002c00050003400170001c004f000f400250004401070007c00070037c003d0020c000d0001400130001c00590007400fb0002c000d0001c00070005c0511000340295000bc00070001c000b002fc00530004c02e30031c00070001c000d00044014b0002c00070001c000700014001700014008b0001c000700034000b0001400e9001c400110001c0049000340029000ac00c70002c0007000d400050001400050005c00070001c004700044000b00074003b000340007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2519 : Span 13 2519 2647 := by
  apply block (n := 128) (bits := 0x1400130001c00070001c006d001c4000d00274000b0001c00070004400c70025c00590005c00070001c00490002c004f000ac00d30001c0007001fc0043000340011000d40007000a4000d002d4009d0011c00070001c00130007c000d0002c005300194000700034000500224001d0001400070001c000b00034018d0001400830004c00070007c010f0005c00110002c002b0001c00070019c000500094001f00034000700394000b000ec00130007400070001c0007001ac003500014000d0002c00070001c00490043c001f0031400070001c00070004c000b0003400050013c00070001c000d00164000500034001d0001c0007000bc000d0022c00050004400070001c000500014000b0013c00ef0001c00070003400430014c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2647 : Span 13 2647 2775 := by
  apply block (n := 128) (bits := 0x3400490007c001d0004400070005c0005002540005003bc00070001c00250025c00130002c00050003400070001c00110011c00c5001b400070001c000b00014001700464000d0007400070004c07510003400290002c00890001c00070087400a30003401750001c00070041c000b0009400050005c00130001c001101654000d0038c00670002c00070001c002b0007c000d0030400070001c000700034000b0004400050001c00070001c0463000a4023b0001400070001c000d0007c0005000ec00250014c000700074001300014000b00184001f0001c002f0005c018d00014008b0001c00070002c003500044002b0029c000d0001c000700014000500034000b002b400070001c001d0001400170003400110001c003d0002c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2775 : Span 13 2775 2903 := by
  apply block (n := 128) (bits := 0x1c000b000f4000d0016400050007c00070011c003d0004c000d0002c00110001c001d00034006b000140017000ac00070001c000b0003400050007c00070001c000d0004400050001400250002c0007001c4001f0001402770013c00070001c006d00074000b0010c00110004c00070014c008300014004900014000d0001c00070004c00050043403370001c000700044001700014000b0003400a70001c00ad01594001d000d4010f0001c00070002c00470052c000d002fc00290001c00070004c02650005c000b0022c00070001c00590003401cf000ec00070001c001f0002c00e5000740005000940007000ac000d0054400b50007c000b0001c004301d5c0011002cc00050019c00070003400050002c00490004c00610001c0035) (extra := [])
  · simp
  · decide +kernel

theorem blk13_2903 : Span 13 2903 3031 := by
  apply block (n := 128) (bits := 0x394000d0001c00070010c0011000a400250002c00070007c065b0014c002500034003d0001c0007000ac000b000ac00890004400070004c0005002b4000d0079c007f0001c00070005c0005003c400490001c0007001ac001100034000b0063400130001c00070028c00250020c00050001c00070002c000d0069400170004400070001c006100014000d0004c000b0001c000700034031300454003d00014002f0001c00110002c00e5000f400fb0005c00070001c001300314001f00094000b0001c00e3000a4004f0004400a30003400070001c00530002c000d0001400070001c001700454001f000ac000d000ec000700124004f00034004901a8c00070001c009500ea400050002c00130001c00070001c000d000440065000340007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3031 : Span 13 3031 3159 := by
  apply block (n := 128) (bits := 0x4c01390001400b50001c000700014000d0001402b30007400070003400c500044000b001fc00490001c001300034003d0005c00050001c00070002c0025000f400df001fc00110001c00070010c01390046c000b0003400070001c02830022c000d003a400170001c010d0002c009d0025c000d000a400070001c00050028c0013000bc000b0001c002b000ac0005000340011001c400070005c000d0002c04bd0003400970001c00070004c000d00014004f0001c000700044010100014000d0063400070001c00070003400170002c00290025400070001c001d0003400110031c00250001c000b000ac002f00014001f0001c00070001c000d0001400d30002c00070001c0007000d4016f00ff401250011c00070001c000b0007400c7) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3159 : Span 13 3159 3287 := by
  apply block (n := 128) (bits := 0x2c00050003400890009400070001c0025000ec004f00034000b0005c00070004c000d000a4002b0007c00530001c00a30002c000d0018400050001c00070010c004f0034c007f00164000b0001c00170003400470007c02a10004400070020c00050002c002f00014009d0001c000d0025c001d0004c00050001c00070031c00110005c002b000ac00070001c00070045400050002c003b0001c00070001c001300124009500044000d0001c000b001940005000740017003ec0007002fc00050001400350002c00070001c0011000bc000d0001400430001c0007000a4000b001b4000d0014c002b0001c00070003400050004400130002c00070001c00050003400250038c00070001c00a700014000b0003400050001c0007000ec000d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3287 : Span 13 3287 3415 := by
  apply block (n := 128) (bits := 0x1c00070005c003500194001d00014000b0001c0013001b4001f0019c000d0001c0007000ac00e30002c004f0022c000d0001c00470009400170003400970004c00070001c00a300044003d0003400070001c00070001400830002c00050001c00070001c010f0022c000d0005c00110001c000b00254001f001240061000d400070001c002b0003400250002c001d0001c00070004400e90003400050001c000700314000b0043c0005001b4003b0001c002f0029c000d0040400110002c000700034003d0001400430138400b30001c00070005c000b001c4000500094000700044006b000ac00290004c00650001c00070046400350001400050003400070001c001f00014000b014bc006d0001c001d00014001300124000d000bc0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3415 : Span 13 3415 3543 := by
  apply block (n := 128) (bits := 0xc4c000d0001c00070004c00050003400110001400470001c000700014060d0002c00170010c00070001c000d0001400590109c00130001c000b0007c0107000ec006d0001c000700034007f00014008b0002c00670001c003d002cc00110004c01150001c000700074000b0013c00050003400070001c000700394025900014001f0002c00070001c001300304000d003c400070001c00290007c000b00014000d0001c00070001c001100034001f0009400070001c00070001400430003400050018400070007c013900014000b0004400070001c00070037c000d000140013000f400070002c000500074000d0012400170001c001100034007100094000b0028c00070001c00050004c001f0052c00070001c000d0002c029500044004f) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3543 : Span 13 3543 3671 := by
  apply block (n := 128) (bits := 0x7400df0029c0005000340007000bc057700014000d0002c01370001c0071000ac002b00044000d0004c000700184000b0003400050022c00070001c00070005c001d0003400290002c0007001fc000d001ac0013000ec00070001c00070031c000b00014003d0038c0007001b40133000440017000f4002f0001c000700034002b00074010f0016400070019c02c500034000b0011c00110001c000d000140053000a400050005c00070002c00430001400a300d6c01010001c011900044041b002fc000b0001c0007003a400490007c00050004c000d0001c00170002c0133000ac00110001c00070001c0005000f400e500034000b0001c00070007c0013001b400050007400070004400050002c000d00014001f0001c0007001c40005) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3671 : Span 13 3671 3799 := by
  apply block (n := 128) (bits := 0x1c002500034001f0010c013d0002c00070004400050016400050007400130001c000d000d4000b0005c00050041c00070045400bf001b400110018400070001c00070020c00050004c00530007c0007000a4000500094000b000bc000d0001c00070028c001f00034004f000ec00070002c00130011c00670003400070001c006b000f40011009ac000b0031400070005c001f00014000d0001400350001c00430002c0049000140025000440007003bc00f10003400e500014000b0001c00650025c00170027400130001c0007003ec000d0002c01a50007c00070001c001d002d4000d002b4000500224000700034003b0004c00970004400070001c00070003400250002c00b3000a400070034c0067000d400470003400c10001c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3799 : Span 13 3799 3927 := by
  apply block (n := 128) (bits := 0x3400070001c00070196c000d00544001f0004c0007004940065000ac000b00014010f0001c0011000940005001b4000d0001c00070002c00050003400130022c00070001c001700274000500044000b001fc00070007c000d0001400290001400710001c00070002c00b5004cc00590001c000700034001d0005c0025000ac000b0001c009d003040005011a400970001c0007002cc00050002c001f0003400070001c0007000bc00e300014001700034000700404000500074000d0004c00110001c000700014001f0002c000d0009400070001c008900034002b000ac00c70001c000b0004400130003402e30001c00070001c004700014001d0002c00e90001c00070013c000d000f400110001c00070004c000b00014000d000940007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_3927 : Span 13 3927 4055 := by
  apply block (n := 128) (bits := 0x7c0115000f400130001c002900034001d003a4000b0001c0007002b40107000bc00b30018400070001c00070002c00170004c004300034000700044004f0031c000d00274000b0001c00df0019c002500074000d0019400070014c00130002c00110005c00070001c000700f1c061f00034007f0029c0007000ac000d000f4009d001c400430001c002f0007c000d0002c001d0001c0007000ec0025000f4000d00094001f0001c000b0003400110079c00130001c00070001c011b004dc00050002c00290001c000d0005c017b0028c001f00044000700254000b0004c006b0001400070001c00070007c006d00094000d0002c00070012400110009400170043c000d0001c001300014000b0003400c50001c0007000f400050010c003b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4055 : Span 13 4055 4183 := by
  apply block (n := 128) (bits := 0x43c00110014c018d00034000b0001c00e5000f4000d000a400170001c00070001c001f0002c001300044001d0001c0083000340005001fc00bf0001c00070001c00350056c00050037c01190001c000d0004c00050002c00050025c00070001c000d00b5c00c10007c00610001c000b01aec002900044002b0001c00070013c0017001b400670002c000d0001c000700014006500034014b0001c00070001c000b004f400710003400950001c001d000ec01010005c00470002c00070001c005300044000d0007c00250001c0007000a4000b00964002f000ac00070001c01b10003400050028c00110001c00070007400050007c00050001c00070004c000d00014000b0001400070001c008b00044000d002d400c1001b400070002c0059) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4183 : Span 13 4183 4311 := by
  apply block (n := 128) (bits := 0x1c00070007400050012400e30041c000d0001c002b0004400430002c0005000f400070001c00970020c001f0003400070001c000b0005c000d0013c00110001c00070001c001300094000d0002c002f0001c000700034007f0025c015d0001c000700044000b0003400170001400070001c0035000ac01510025400050002c000700304000d0007400110001400070001c00070037c000b0022400130005c000700034000500124003d0001400590001c000700034001f000bc00430019c00070001c00050004c000b0003400070001c0017000ac0011000ac00290003400070002c0125003ec000d000d4004f0001c00130022c00f100a84000b0004400070010c00050005c03550007400070001c00070002c010d0003401330004c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4311 : Span 13 4311 4439 := by
  apply block (n := 128) (bits := 0x3400ef0004400070001c000d0019c00130002c00530001c013d00094000d0005c0083002d4000700034000b000a40005000bc001f0001c00070004c00590001401390002c00070028c00950039402830004400170001c003b001fc000b00014001d000340007004e40005000140025002b4002b0001c00110007c006b00124000d0001c00070005c002900034000b0004c00070001c000700014002f00034008b0007400070002c004f0001400430040400070001c003d00014000d00184000b0009400070001c0025002fc000d0014c00070001c00070002c008b000ec00050027400070004c007100044001f0005c000b0001c000d0001400c50142c00050001c00070007c000d0002c00650009400110001c00250011c0115000d400d3) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4439 : Span 13 4439 4567 := by
  apply block (n := 128) (bits := 0x1404690004c000d0002c00070001c002b00034002f0001400110001c000700014000b0003400050001c00070001c00130001400050003400290001c001700044000d01d2c00670001c00070038c00430034c000b0012400470001c007f0003400610034c00110001c00070002c003b0005c002b0034c00070001c000d000bc00050007c000b0001c00070004400a700494004f00094015b0001c00070002c009d001b40017004cc0007001ac00050004c0011000f4000b0001c00070007400050022c003d0001c00070001c00050002c002b0003400350001c00130027400df0007c00050010c00070001c00b500094000d000ec00070001c00490003400110002c000d0004c0007001c400170003400c10025c00070001c000b000140005) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4567 : Span 13 4567 4695 := by
  apply block (n := 128) (bits := 0x1c000d0018400110037c002b000ac00070001c001d0145c000b0009400070001c004f0004c0017003bc000d0004400070002c00490029c004700574000d0001c0043000a4001f000f4000b0001c00070001c001100074003d0003400890001c002f0002c000d0009400050001c00070001c001f002d4000d00044000b0001c0007005bc003b0010c00e50007c0007000d400430002c001d0001400070001c001100194001300184008b0057400070001c000d0009400050007c00250001c00070005c01150002c01b1000bc000700034001f0013c000500074006b0001c000b00544008b004dc00050001c00070001c00050001400170002c00130001c00070013c000500014003500034000700094000b00044000d0007c001d0001c0107) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4695 : Span 13 4695 4823 := by
  apply block (n := 128) (bits := 0x31c006d0001c00070007c002b0020c000b001840007000ec001300034009d0052c00070001c00070002c000500034001d0001c00070001c000d00094012500014000b0001c000700224003500ea4001f0001c00070003400050002c000500014007f0001c014b00044002b000ac00130007400070001c00170010c00590003400070001c00070009400530002c00110003400070007c00b30004c003b0138400070001c000b0001400490005c000d004f400070004400670011c02950002c00070001c0013002b400d300034002b002fc00070001c000b0001400110043c00170001c00c500014000d0058400610002c00070007401c9001b40119003ec00070001c000700034000b001ac00950001c00070005c004f000bc00130010c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4823 : Span 13 4823 4951 := by
  apply block (n := 128) (bits := 0x79c01b1000d4000b0001c00590004c04630007c00250003400070001c00e50002c000d002cc002f0001c01510005c001100014000d0001c0007003c4008b0003400bf001fc00070001c001d0013c00ef0002c00df000440007000a4000d00dcc00170004c00070001c000b000ac000d001c4003d0001c00070001c00110001400490002c00070001c0007000340013000bc00050005c00070011c000b0007c00050004400070001c000d004040025010fc003b0002c00070004c000d0010c02d7001b400070001c0011000ac000b00014000d0016400070001c00050025400050028c000d0001c00070056c003d000440005000d400070001c002f0005c000b0003400070001c00250001400c10004c001f000a400070002c000500194000d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_4951 : Span 13 4951 5079 := by
  apply block (n := 128) (bits := 0x20c0013000ac002b000a400070001c01610003400050002c00430007c000700224000500074013d0001400070001c000b004cc0025000d400050001c00070019c000d00044007f0002c00170001c00070012400050001400130001c00070022c000b00164001d000ac000d0001c0007000f4002f00194006b0002c00070005c00c70004c007f0003400070001c017b00044000b0001400050014c00070018400df00014000d00074016f0001c00130010c00170001400110001c000700434001f00034000b000ac002b0001c00070038c00050003400610004c00070002c000d003a400050005c001d0001c001f00014000d00014000b0001c00070003400b50010c00110007c00fb0001c00070002c00050001400050001c00070001c0029) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5079 : Span 13 5079 5207 := by
  apply block (n := 128) (bits := 0x5c0007000ac00250018400110002c00970001c002900014000d00994015b0001c00070007c000b00124000d0001400490001c00170003400050124c000d0002c00070014c008b00034004f0004c00a70001c0007000bc000b0009400f10001c00070001c000d0005c001f003c400070001c00d3003bc00130001400050004400070003400d3002d4000b0045400070001c000700034001f0001400170037c00070002c0011001ac01010003400250001c0065001c4042d00014000b00034000700074017f000ac000d0004400130001c00b30002c000500014000d0052c0007004cc006100034011b00304000b0001c00110010c001f0003400470001c00070009400170002c003d0049400070001c00070019c000d0004401a5002b40007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5207 : Span 13 5207 5335 := by
  apply block (n := 128) (bits := 0x7c002b0002c00070003400650012400b5000f400070001c001d00034000b0004400350001c00070057400050007c019900314004f0001c002f0011c009d0001400130003400070001c0059001b4000b0005c00070001c0007000740005002cc000d000ac00070002c007f000440005000ec001f0001c000700274002900034000b0001c00070001c0119000f405650003400110001c00130002c000d00014010d000bc00070001c005300124006d0019c000b0001c00ad0003400050001400050004c00070001c00e50002c00250001400070001c000d000a40047000740011005d400070013c000d0037c00130019400070001c003b0001400050002c001f0031c00070004400c1009ac002f004dc000d0001c000b0004c008300034001d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5335 : Span 13 5335 5463 := by
  apply block (n := 128) (bits := 0x94003b0003400170001c000700044003d00634000b0003400070001c000700254000d0031c0005003a400070002c00050038c00110004c009d0001c0007000340043001b4000b0019400070001c001f002b400250058400070001c000d0002c00130007c00050001c0007001fc001700634000500074000b0001c001f003c4001100124002f000a400070004c00f10002c000500184000d0001c00ef0031c00250005c00050004400070046c00250028c01510003400130001c0047004f4000d0002c002b0001c0007000d40011005bc000d0001400170001c000b0003401330004c00290001c00070001c000500034058f0002c00070001c00250025c0005000340005001ac00070005c000b0014c00050020c00070001c0011000140043) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5463 : Span 13 5463 5591 := by
  apply block (n := 128) (bits := 0x1c00070059c000500014000b0007400070037c000500014003b001c4000d0001c00110002c00250003400130001c0007001640043000a4006700034000b0001c0007001ac000d0004401cf0001c00070046400490002c000d0012400e50001c00a30003406df000bc000d0001c00070056c002500034010f0009400070001c001300434001f0002c00050005c000700074000d00044003d0001400470001c000b00184000d000f400050004c000700034001f0001400c50002c00110001c0017000340005005fc00970007c00070001c000b000940013002fc00610001c000700044001f0030400050002c0007000a400050005c000d0007c00590001c00490004c000b00124000d0001c00070001c001f0007400050001400710001c00fb) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5591 : Span 13 5591 5719 := by
  apply block (n := 128) (bits := 0x94000b0001c0115003ec01750005c00110028c00070001c000d0002c008b0004c00070001c000700074003d00454003b00124000700034006d000f40071000d400170001c00610007c00130002c00050001c00070001c0005000ac00110003400070001c000b0029c001d0010c011b0003400070004c015d0001400470002c00070001c000700014005900014000d0001c00070025c000b002cc0005000a400130001c0101004e400110003400050002c0007000bc003500014001f000ac00070001c000700014000b0004c004f0004400070007c004900014000d0005c01070001c000700034006101a74001d00224000700094001100034000b0001401510001c000d0020c00050046c00ad0001c00070002c000d00274001f00044002b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5719 : Span 13 5719 5847 := by
  apply block (n := 128) (bits := 0x14001d0013c00070001c001f0014c00a70002c000d004dc00070019400050009400b50004400b30001c000b000bc00050003400050001c00070001c000d0004c00c70002c003b0001c0011000a4000d0007c018d0043c0007000ac000b0005c0097001b4010d0001c00130003400050004400250002c00070001c03730003400050034c001d0001c000d00184000b0001400170004c000700394016100cac0005001ac017b0001c00290052c00490007c000d0001c00070001c002b00044000b000f4000d0001c0053000ec002500034003d0001c00070002c00890007c00050003400110001c00350004c000d00014000b0001c00070001c00170011c000d000bc008b0001c001d0002c00050013c000d0001c00070001c002500034002b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5847 : Span 13 5847 5975 := by
  apply block (n := 128) (bits := 0x1c00050003400050002c00070001c000d00044001700574004f0001c00070001c000b0001401390001400350001c00070046c0013000f400110002c00070001c00ad00fc400250005c000d0001c00070010c000b0003400290007c00070004400970001405cb0003400070001c0007001640053001fc0191000bc00070001c007100014000b0007c00130001c006d003a4002500274000d0009400070002c001d000340005006dc00070001c00070005c00950004c000b000ac00070001c000d003c4015b00224017f0001c00070002c00110099400050001c00070003400130007400170007c000b0001c00250003400050009400050004400070001c001f0002c06790003400070001c00070001400290007c018d0003400070001c0011) (extra := [])
  · simp
  · decide +kernel

theorem blk13_5975 : Span 13 5975 6103 := by
  apply block (n := 128) (bits := 0x2c000700314002900014000d0097c006b0001c000700034000b002d4001f0001c00070001c001100034063d0025c00070001c010f0007c001d0069400610001c00070010c000d00434000b0004400bf0001c0013000ac000d00014002f0001c00070002c00170001401850009400070001c001100034007f00074000b0004c00070025400c70013c00430003400070001c00070002c007f0004405cb000340007001c400050037c001300014000b0001c00890013c002b001b4000d0011c00070031c00050002c0059004f400170001c008b0004c00e5000340043000f400070001c000d0004400d30003400070001c008300014000d0002c00490007400070005c051700014000d0001400110001c000b00034002b000ac0067000a40007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6103 : Span 13 6103 6231 := by
  apply block (n := 128) (bits := 0x66401a5000ec00070001c00050007c000b0007400110001c00070005c0013003ec00c70003400070002c00050034c000d0001400490001c00070004402ef00094000b0001c00070004c0061000340017000ac001d0001c00590002c00050003400110001c00070001c00670007c00290013c000b0001c0007001fc000d0022c00a70005c000700044003b0002c00350046c00250001c00070003400e50004c01010001c00070001c002f000340011005ec001f0001c000d0022c01370002c01070001c00070001c0013000a400430001400650001c000b00124003d0004c000d0058400070009400050005c00250002c000d0001c00e30007c0011002b40427004640007000d4000b0001403130003400070001c002b000740097005bc0013) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6231 : Span 13 6231 6359 := by
  apply block (n := 128) (bits := 0x13c000d0005c000b0001c00070001c04930004c00ef0038c006d0001c00290002c002f00254006100044000700074001f000340005004cc000b0001c000d00014013d000140005000d400070001c00110002c002b0019c00070001c00070009400050001400250004c00070005c001d00014000500044000d0001c007f0011c00050002c00050001c0007000bc001f0018400130003400ad0001c000b0001400170019c00050001c00070001c006d00074000d0002c00070001c001f0004c003500044000d004e40007005fc000b0003400050005c00290001c000700494004f002fc00830002c00070001c000d0019c001d00014002f0001c000700014000b0007c00050001c000700034002500044002b0004c011b0001c0007002d40047) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6359 : Span 13 6359 6487 := by
  apply block (n := 128) (bits := 0x1c0035000bc0013001c4001f0001c00070001c00050002c00050003400070001c001700014000d000a400fb0001c00070004c006100014000d0102400110001c0007001b400050002c000d0001c00070001c00bf000340005005ec00130001c000b00044001f0019405ad0001c00070001c000d0022400050002c003d0001c00070001400290004c001100094000700034000b00994001f00014004f0001c00070031c00b50001401e70002c000700044001300274003b0003400070001c00070022c000b0001401190003400070001c0005008740011000bc00670001c0025000a4000500094000d0001c00070001c001700034000b003a400c10001c00470001400430003400130007c00070002c002b006bc015d0028c00070001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6487 : Span 13 6487 6615 := by
  apply block (n := 128) (bits := 0xf400c70001c00f10001400170002c003d0001c000700034018d000140005004e4001d0001c000b000340011002d400050001c00070001c0005003bc00530002c001f0001c0139000ec015b000ac002b0003400070001c000b0007c000d0009400890001c0007003040005004e4000d0002c00070001c00110018400130025c007f0001c00070007c000b000340005000a400070001c00590045400b30004400070001c001d0004c000d000d4002b0027400070001c000500094000b0001400070001c00110003400a300014001f0068c00070002c00830046c00170013c00470001c000d0007401cf00044000b0001c00070001c000d0014c001f0004c00070001c00490002c01a50013c000d0005c00070007c009500304000500184000b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6615 : Span 13 6615 6743 := by
  apply block (n := 128) (bits := 0x10c00050002c00070001c006b000f4000500034004f0001c00070004c000b0011c0005005d400590001c019100a54000d00094002f0002c00070001c001d00044000d0057400130001c001f00034000b0010c03a90022c00070001c0017000ec00050019c00110001c000d00394009d0004c00c50001c00070028c01b700074000b001fc00250001c00070004400050005c000d0001c00070002c0013000bc01070014c000d0001c0007000ac016700034000b0001c00070001c06850007c001d0003400170001c00070002c017f0020c00250001c0007000440049000d4000d00194000b0001c01990003400ad0016400130001c00070005c006d0002c00110007400070001c002f000ac002b00034010f0001c00070001c000d0004c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6743 : Span 13 6743 6871 := by
  apply block (n := 128) (bits := 0x11c000d0009400110001400070001c00130005c000b00074000d000f40007000d400050004c001f003c4000d0001c00070039400050049400890004c0007003a400a70010c000b0003400290001c00070009400110013c001d0001c00070002c00ef00184000d0001401150001c0071000340005000ec000b00044000700164002f00034007f002b400430001c01bb0002c00050003400350007400070001c000d00014003d000a4000b0001c00170013c0049000f400950001c00070003400c70002c006d0004400830001c00070003402e30001400b50001c00070001c001f0005c01370004c00070001c001100014014b0002c00c10003400070001c00250001400290018400530001c000b000d4001300044000d0001c0007000740065) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6871 : Span 13 6871 6999 := by
  apply block (n := 128) (bits := 0x1c00070004c003b00034000b0016400070001c01c10007c003d0004400050001c00070002c000d000f400250001400130001c00070010c000d00014000b0013c000700034002b000ac000500014013d0001c00070002c01190004c001f002d400070005c015100044006b00034000b0001c001d0007c00650001400430003400070001c00130002c0049000ec00110001c000701114001700404000d0056c00070007c002b000ac00e50001400070001c00290004400b50002c001f0001c00070020c000d005ec00350005c002f0001c000b0019c000d0009400110001c00070001c05fb004e4001f0002c00070001c004f00034001d0031400050001c000700044000b0004c002b000ac00070001c000d0010c001f0001400050002c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_6999 : Span 13 6999 7127 := by
  apply block (n := 128) (bits := 0x6dc000b00034000700044001d0142c008900d6c00070001c00170002c003b0007c000d0004c00070001c000500034001100014000b0001c000700454017500034002b000ac00070052c00f10002c00130009400070001c009500124000d0046c0029002cc0007004dc007f0001400430019c00e90001c00070003400110002c0017000d40007003bc007f00034001d0034c015d0001c000b001ac00050009400050004400070001c000d0007c004f0002c00710001c0061001b40083000a4003d0001c00070001c000b0001401b70004c000d0001c00070007c00e30003400050002c00070059c0017002fc000500034001f0001c000700094000b0028c00250011c0007000ac002b0029c000d00014001d0001c00110014c00290005c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7127 : Span 13 7127 7255 := by
  apply block (n := 128) (bits := 0x340017000140053006ec00070019400290002c00050001400130001c000d00464006100094001d0007c00070001c000d00124003b0005c00490001c0035006bc002b0002c000d006140007003ec006d00014003d0007c000d0001c000b0001400430031c0139000740007000a400130009401b10002c00250001c00070009401070001400050001c0007001fc000b00044000d0001401010001c00070005c002b000ac000d0002c00070001c00a30003400a70007c00110001c000700164000b0014c00130001c000700094000d0025c0017001c400070001c000700044000d0011c00490039400070003400050004c000b0043400070001c001f000bc0005000ac00110005c00070002c00050043c00050003400070001c00130013c0025) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7255 : Span 13 7255 7383 := by
  apply block (n := 128) (bits := 0x1c00e50007c006b0002c00110004c00070001c008b00124000d000a400070001c000b0037c004f00014000d0001c00070004400050003400130002c00070001c001d000940005000340025001640007000f4000b0001400110029c00070001c01a50004c000d0018400050002c0007000340005000bc001f001b400070001c000700074000b0005c009d0001c0007002d400050019c00250003400970001c002b000ac0011003a4069d0003400070001c000500124000b0004c00170001c00070011c001d00274000d0004400070002c017b000a4001f0013c003d0001c002f00314001300034000b0010c00070005c0011000140071001ac00070001c00070002c000d0007400d30001c00070004c00b30022c005900044000b0001c0133) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7383 : Span 13 7383 7511 := by
  apply block (n := 128) (bits := 0x2c00130001c00070005c00610007c00a3002b400070014c000b0007400250004400070001c0029000d400050004c00050002c0007001ac00050007c0017000ac00070001c001100274000b0034c000d0001c0007005d4001300034001d000f4003b0001c00070025c002500034003d0005c00070001c01990074c000b00034001f0001c000700194000d001240005001fc00070002c00430007c000d0007400350001c00170003400050043c000b0049400070001c000500044000500094014b0001c000d0002c06f10009400670001c00070001c010d0004c00050010c000b0001c00c7000ec003d00c04000d002fc00070001c00050002c008b000ac000d0001c00130004400890003400170001c00070001c0005000940095000340167) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7511 : Span 13 7511 7639 := by
  apply block (n := 128) (bits := 0x25c011500034009d0001c000700044000b0001400050001c00070001c00670001400130056c00170001c00b3000340005000a40011000740007000ac018500394000b0007c00070001c000d0004c00050013c01c90001c00070002c013d0001400bf00124006b0001c0007000f400df0007c000b0001c00070001c00530010c00110011c000d0001c001f0002c001700034007f005bc00070001c002b00094008300034000b0001c0007004cc000d00014007f0001c00070007400610002c000d0005c00650001c00070003400110007c0035003bc00070058400e90003401390022c00070001c00070009400c10002c00250004400070004c000d000ac019100124004f0001c000b00014000d000bc00050001c00070003400110022c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7639 : Span 13 7639 7767 := by
  apply block (n := 128) (bits := 0x25c009d001b4000b000ec000d0001c00170001400350004c00050001c00070002c00110001400530003400430001c00070082c000d0059c000b0012400070001c00130005c000d0004400070001c00070002c01cd0019c000d00304000700184010700034001f00014000b0001c0011000940005000340017000f400070038c000d0002c0005000bc010f0001c003b004dc001d000440013000a400070003400d30019c01bb009ac00070001c00070003400d30002c002500434000700094004f0004c002500034008b0001c000b00014052f000740115000340007005ec001700044000d0002c00070001c001301954002f000f4000d0001c000700454000b0019400350046c00110001c000700994002500034001d0002c00070001c001f) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7767 : Span 13 7767 7895 := by
  apply block (n := 128) (bits := 0xbc00070001c000d0034c0013000f400110001c00070002c000d001640043000ec00070003400050007c001d0005c000b0001c00070004401330001400250066400070011c00350002c00b50003400070001c00070007c03c70019400110003400070001c0151002b4002f0007401750001c00a70022c003d0002c000d001c40007000440139000f400250004c00670001c000b0005c002b00034001f0001c00070001c00290001400110002c001d0001c00070010c000d0037c0005000d40007006c4000b0001400170022400070001c0007000340709002cc00670002c00070004c00250027400050009400070001c000d002fc000b000ac00ef0005c0007000a401a30010c00050001400130001c003d0109c000500014000d000440007) (extra := [])
  · simp
  · decide +kernel

theorem blk13_7895 : Span 13 7895 8023 := by
  apply block (n := 128) (bits := 0x4c000d00074000700494003d0002c00250001401370001c001f0029c00050003400e9000440007006dc00130046c000500614002b0001c004f00014000d0002c00e50028c00070001c0011000bc000d0041c00290001c000b0003400950007c00430009400070043c00250003400fb0002c00590001c000d0019c00050005c001300544000700074000b0020c00490040400070001c0011001fc010d0088c00710002c00070010c00a30004c0005000a4000d0001c0025001fc000b0004400e30001c00070019c001d0001401150003400070001c001300644000d0001401d30001c00070005c00c10007c000b000d400530001c002b000340277012f4000d0004c00070002c0005000340029000f400070001c00070034c001700034000b) (extra := [])
  · simp
  · decide +kernel

theorem blk13_8023 : Span 13 8023 8151 := by
  apply block (n := 128) (bits := 0x5c00290002c011b0001c00070001c000d0004400050019c003d0001c000b0004c001f001b4000d0001c000700254002f000ac00170002c000d0001c00070001400050003400050001c0007000ec000b0001400430003400070001c00d300044001d0027400490002c00070001c01670079c000d0004c00070001c00070022c000b0009400110001c0007006bc014b00034002b0007c01190001c00170001400130007400470013c000700044000d00014000b0031400070001c002900014000d001c400050001c00070002c00050005c00110019400070001c0007000940043003c4000b0001c00070001c009700a54002b0007c00130001c00070002c006701834001700034000700124001f00014000d00694000b0001c0007000f40011) (extra := [])
  · simp
  · decide +kernel

theorem blk13_8151 : Span 13 8151 8279 := by
  apply block (n := 128) (bits := 0x1c000700034019900094000d000a40007000bc000b0003400c5001b400170001c009d002d4001100034001f0002c00070001c000d000f4062b0007400490001c010700584000b0001400050004400070003401b1003a4001f0016400250001c006b000d4008b007ac00130001c00070007c0011004cc000b003ec001d0001c0007000140017005d4001f0003400070002c002b0004c000d0004400610001c00070001400c700724000b0001c000700094050b0068c001f0005c00070001c00110002c018d0003400050001c00070001c000d00184017f00034000b0001c000700124000d00044003b0004c00070001c002b0002c000d002fc00070001c001d0003400250001400050001c00070001c0065002cc00130001400070001c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk13_8279 : Span 13 8279 8337 := by
  apply block (n := 58) (bits := 0x704000b0001c000d0007c00610014c00110001c00070004c000d0002c0005000f4001f0001c00070028c002f0056c000d0001c000700044001700074006d00094000d0001c00c10001400050002c0151000ac0007003c400e500014001100034003b0001c000b0007c000d0004c00350001c00070001c004300014000d0002c0095) (extra := [])
  · simp
  · decide +kernel

theorem span13 : Span 13 87 8337 :=
  (join (join (join (join (join (join blk13_87 blk13_215) (join blk13_343 blk13_471)) (join (join blk13_599 blk13_727) (join blk13_855 blk13_983))) (join (join (join blk13_1111 blk13_1239) (join blk13_1367 blk13_1495)) (join (join blk13_1623 blk13_1751) (join blk13_1879 blk13_2007)))) (join (join (join (join blk13_2135 blk13_2263) (join blk13_2391 blk13_2519)) (join (join blk13_2647 blk13_2775) (join blk13_2903 blk13_3031))) (join (join (join blk13_3159 blk13_3287) (join blk13_3415 blk13_3543)) (join (join blk13_3671 blk13_3799) (join blk13_3927 blk13_4055))))) (join (join (join (join (join blk13_4183 blk13_4311) (join blk13_4439 blk13_4567)) (join (join blk13_4695 blk13_4823) (join blk13_4951 blk13_5079))) (join (join (join blk13_5207 blk13_5335) (join blk13_5463 blk13_5591)) (join (join blk13_5719 blk13_5847) (join blk13_5975 blk13_6103)))) (join (join (join (join blk13_6231 blk13_6359) (join blk13_6487 blk13_6615)) (join (join blk13_6743 blk13_6871) (join blk13_6999 blk13_7127))) (join (join (join blk13_7255 blk13_7383) (join blk13_7511 blk13_7639)) (join (join blk13_7767 blk13_7895) (join blk13_8023 (join blk13_8151 blk13_8279)))))))

theorem blk17_87 : Span 17 87 215 := by
  apply block (n := 128) (bits := 0xa4002b0001c000b000f4000500014000d0001c000700044001f000ec00250002c00070001c0007000140025000340409000d400070001c000b0001400110007400130001c00070043c000d0001400c70002c00070001c00170001400290007c00070001c000700034000b0004c00050001c00070001c002500034004f0010c001d0001c000d0001400110005c00050001c00070001c001300124000b00014003b0001c001f00124003500014000d0004400070002c0067000a400050007c000d0001c002b000ac00c700094000b0001c00070001c00110045402a10003400070001c00070002c000d0007c00130001c00070005c000500014000d00044000b0001c001d00034028300014002f0001c00070001c00290002c0005000f40025) (extra := [])
  · simp
  · decide +kernel

theorem blk17_215 : Span 17 215 343 := by
  apply block (n := 128) (bits := 0xac002b00044003d0001c000d0005c00050001400050002c0007000bc000d0010c001f0018400070001c0011002d4000b000ec000d0004c00070001c0005001fc001700094000d0001c002500014001f0004400590001c00070007400530011c000b00034004f0001c000700014000d0010c02770005c00070002c000500124000d00014002f0001c00070004c0005000f4000b0001c00070001c001d00034003d0001400070001c00170002c001f00034016f0001c00070001c000d001b4002b000ac000b0001c00070088c000d0039402650001c00070003400350002c04e10004c00070001c0007000440005000bc00250007c00070001c00050001400470003400070001c0043000f400130002c00110003400070013c003d00124001d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_343 : Span 17 343 471 := by
  apply block (n := 128) (bits := 0x4c0133000f4000d005d400070001c000700034003d000a400110001c00070001c004f00034000b0001400130001c000700184001d0003400050001c00070002c000d0007c0005000ec00070001c004900dcc000d0004c000b0001c00070003400650010c0011000bc00610001c00070002c00290007400250001c00070001c0013006640005001b4000b0001c00070079c0017000d40005000340007000f400050002c000d0013c00070001c000700c4c00110010c000d0001c00070001c002b0014c00250005c00070001c003b000a4002f0002c00130004400070001c0047003c4001f0003400070001c000b0025c000d0012401150007400070007c00110004c000d0002c00070001c003500034002500014001f0009400070001c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_471 : Span 17 471 599 := by
  apply block (n := 128) (bits := 0x1c00070002c0011009ac004f0007400070001c00170001400050007c000b0003400070001c00490019c000d0004400070001c001f0002c000500164000d0001c00070009400df0005c00130007c000b0001c00110010c000500034002b000ec0007001fc000d0002c04bd0014c00070001c00070004c000d000440017000a400070001c0005001ac000d0001400070001c00070003400250002c003d0019400070001c0005000340071000f400070001c000b000bc000500014002b000ac00070001c00670004400050002c00070001c001d0120400b50007c00290001c00070001c000b00014006100094000d0001c000700014001300034011b0002c00070001c00590007c00050003400070001c000700044000b0005c05bf0001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_599 : Span 17 599 727 := by
  apply block (n := 128) (bits := 0x11c00430001c0007000d4000500014000d01114000b0001c0007000340025000f4032b0001c00070007400050002c003d0005c00070001c000d00014001f0004c00110001c00070010c000d0013c00a30001400890001c0007000ac00830002c000d0001c0007000440013012c4000500094000d0001c000b0013c006d0003400350007c00070001c00290001400110002c00590001c002f0005c000d0001400470012400070001c000b00074000d0007c00070001c006b000f4002b0009400130002c00070001c001f0003400170001400530001c0007005bc000b001b400430001c0007000a4000d0004c001d0001400070001c0061000d4003b0019c004f00044000700034000500094000b0007c00250001c001300034002b000ac002b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_727 : Span 17 727 855 := by
  apply block (n := 128) (bits := 0x7c001d00034003b0004400070001c002f001b400050003400070001c00070025c00590002c050b0001c00070001c001100014000d0009400290001c000b0022405ad00074001f0001c00070019c00170003400970002c002b0001c00070004c0061000340095001fc00070001c000b00014001f01444008b0001c00110001400470005c001d0002c000700034004f000940005000a400070001c000700034000b00044001f0001c00070001c00050031c00350004c00170001c004f0046c0005019e406490003400070001c000500014000b0034c00070001c0007000940013005ec000d001ac00070002c00710004400290001400070001c000700014001f00034000b0001c00070004c000d00014003b0003400110001c002b0002c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_855 : Span 17 855 983 := by
  apply block (n := 128) (bits := 0x1c000b0005c000d0007c05fb0001c000700034026b0028c00d30002c00110001c0007001ac00530004c00890010c00070001c000b00254001700034006d0001c000700044000500b5c003d0002c0007001240013000ac000d000f4002f0001c004700094000b0007c000d0005c000700194004300034004f0016400070001c00070073c006700034007f0001c000700044000d0007c000b0003400070001c0017000ec000d0018400130001c00070002c0005000ac0011000ac00070001c0007000340043000bc000b0001c00070001c00670004c000500014001f0001c000d0002c00350030400050001c00070001c000d0007c004900014000b0001c00130011c0011003c40017000940007001c400250002c006b000ac000d0001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_983 : Span 17 983 1111 := by
  apply block (n := 128) (bits := 0x1400070001c00950016400110003400050002c000700224000d0001400130010c00170001c003500124000b0028c002500044000700094001d00014000d000bc00470001c008b000340061001fc00290001c00070005c001100034000b0001400070001c000d001b40005001fc00050001c00070002c000d0007400050004400070001c00070117400170014c000b0001c00070001c00050001400050004c000d0001c00110002c002f000a400650001c0007000ac0043000ec001d00034000b0001c00070012400130004400490001c00070001c00250002c000d0009400070001c001f0013c00a701d4400610001c00070004c000500034009d0007400070001c00070001400290002c00970001c0007000bc000d000440005000140013) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1111 : Span 17 1111 1239 := by
  apply block (n := 128) (bits := 0x12400890037c00650001c00170019c00250004c000d0001c00070007c004f00044000b0133c000d0001c00070022c000500034001f0014c00070002c00130005c00830003400110001c003b0169c000d000ac000b0001c0007000a4002500014000d00094003d0001c00070002c007f002d400170001c00070001c009d00034021d001ac000b0001c0007000bc001f0029c00110007400070001c000d0002c03970013c00490001c004300124000d00094002b0001c00070003400050004c001f0011c00b30001c00070003400ad0002c02830001c00070025c001700cdc00110003400070001c000b00194001f000f400530003400070001c00430004c000d0002c00250001c00070009400970005c000d0004c000700074000b000340005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1239 : Span 17 1239 1367 := by
  apply block (n := 128) (bits := 0x2c0047000340013000a400070001c0007000d4008b00034000b0001c00070001c000d0007c00050005c00070001c00250002c00110009400a70020c0007000340005001940067003c4000b0001c002b002cc00050010c00050004400070013c003b0002c0029002b4001f0001c001d001fc003d001c4009d0003400070001c001100094000d0004c00350001c00070005c00670002c000d0028c00070018400050011c00970004400070001c000b000740013000340005001640007001b4000d000a400170002c00070001c001100094000d00dcc0025000bc00070004c000b0010c000d000ec00070001c000700034001d00044001f0002c0007000f400a3000d400050001400130001c000d0007c000b000ac00050001c00070001c0029) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1367 : Span 17 1367 1495 := by
  apply block (n := 128) (bits := 0x3400070001c001d00184000d00014000b0001c00290001400050013c000d0001c00070001c00130002c02650007c00070001c00830027401150003400430001c0007000d400170004400a3000ac00070001c004900094000d0002c00250001c00070001c00050004c000d0001400110001c000b00034003b0005c00130019c00070011c000500034001d0002c00430001c000d00044007100014038b0001c00070001c000b0004c0025000ac00170001c000701b6400050007c00110002c00070001c000500014009500074000d0001c00130010c000b0003400050001c00070004400610007c006d0003400070001c00070001400c500124003d0004c00070014c002500634000b000f4001d0001c00590003400170007c00b50001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1495 : Span 17 1495 1623 := by
  apply block (n := 128) (bits := 0x140005000f40007000ec00050003400110001400070001c000d0004c006d0002c001d0001c00070009400490020c001700124002f0001c000b0034c009700014000d0001c00070001c002b000ac00610002c000d0001c00070031400110003400a30005c00070001c000b0001400050003400070001c000701654001f000f400430002c00070001c004f00014000d0001400070001c001700254000b000bc0059002d400070001c00110003400c70001400070001c0067001c401f30019400c10007c00070004c000d0005c000b0004400070001c0007000a4000d0001400050001c00070002c00050031c00350007c00130001c001100034008900014000b0029c00070001c001f000ac002b00034006b0001c00070002c009d000440005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1623 : Span 17 1623 1751 := by
  apply block (n := 128) (bits := 0x43c00490022c00670025c00070031c0013000f4000d0002c00170001c0007000ec003d0004400830001c000700304000b0003403a90001400070001c001d0007c017b0011c004f0002c00070005c000d0001400670014c00070001c000700014000b0001400130001c000700034000500044004300014007f0001c0007000740017002d4001f000a40007002cc02b30004c000b0018400110001c003d0007c004900094003b0003400070002c004900014000d0005c00070001c001300044001d00c04000b0001c00070007c00610003404810001400070001c00710002c00050003400110004c0007000bc000d0019c000500034000b0001c006500094000d00074008b0001c000700044002b0002c001300014009d0001c0007000340035) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1751 : Span 17 1751 1879 := by
  apply block (n := 128) (bits := 0x1c00170004c00050025c00b50002c00070004400430007400b30003400070001c00250011c000b0009402b30003400070001c00050005c00110025400070001c00070004c002b0007c000d0001c00070029c006500034000b0004c00070001c0035000bc00430003400170001c00070002c006d000940049001fc00e30001c000700014000d00164000b0001c00070001c002900014000d0007400070001c00d30002c002b000ac003d0004400070004c00d30013c0043000f4000b0001c000d0009400470001400250001c00070001c00110002c0005000d400130001c00c50039403550037c000d0022c0007000a400c7002d4009700044000d0001c00070007c00bf0002c002b0001c00070001c009d00184002500034001f0001c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_1879 : Span 17 1879 2007 := by
  apply block (n := 128) (bits := 0x4400070001c0007001b4000d0018400df0001c0007001640083000d4000b0005c00070001c0011000340067000f400050007400070002c001f00034003d006c400290001c000d00094000500044000b0007c000700124004300c4c00490001400070001c00530002c001f005d4000d0013c0007002fc00670004c007f0028c000b0001c00070005c00050003400c70019400070001c001f0002c00250003400070001c0013000ac000d00014006b000bc000700074003d00014000d0022400110001c00070003400050002c000d0004c0007002d407570003400050007c00590001c000b00044002500034063d0005c00070001c000d0001400130002c00070001c0007000ac000d000d400110001c000700034000b00014002f000140071) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2007 : Span 17 2007 2135 := by
  apply block (n := 128) (bits := 0x13c00050010c000d0001c001d0037c00530020c000b0001c00070009400050001400250003400070001c00070002c00a30001400490001c0007000440017000ac000d0004c000b0001c004300074051100274000d0001c00070007c00b50002c0011000ec00070001c000700e5c00130005c001f0001c00070001c000d001fc00050001400470001c000700184001d0002c002f0001c0007000340043003c4001f000ac00170001c000b0003400110019c004f0001c00070022c00250038c00050002c00130001c006d0014c00650007400490003400070005c000b001ac004f0010c00070001c003b0054400050004c000d0002c00070001c0011000bc001f000ac002b0001c000700014000b00034001d002b400070001c00130009400e5) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2135 : Span 17 2135 2263 := by
  apply block (n := 128) (bits := 0x19c000d00124003500014000b0001c009d003bc000d0013c0005001ac00070003400050002c00170004400070001c00070003403e50007c0013003940007000ac00250001400a3000f400d30001c00110001400b30002c00290003400070001c007f0004c00470007400070001c000b00014013300044000d000ec0007000d4007f0003400050002c00070001c00130007c006d0003400050001c00070001c000b000ac000500034001d0001c00ad00124000d000a400050002c00070001c000500044000d0016400c50001c000700034000b0010c001f0001c00070001c002f0003400130001400110001c000d0007c0373001b400170001c000700254003b000ac000b0011c00bf0001c006b00044002900014000d0001c00070002c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2263 : Span 17 2263 2391 := by
  apply block (n := 128) (bits := 0x7400070020c002900034003b0007c00170001c00250004400050002c00050014c00070001c001f001b4004f0004c00430001c000b00014000d000ac00110001c00070005c0047002b4006b0002c00070001c00070003400130025c00050001c000700044000b0009400a70007c00c70001c000d0010c0017002fc00050002c00070004c00710022c00110001400070001c000700014000b0007c0101000ac00070001c00fb0037c00050005c000d0001c001f0009400c10003400250001c0007000bc001d0010c000b0003400950001c00070019c00110004c00530001c00070002c00050011c000d0001400070001c00070003400050007c000b0004400070028c00130003400250013c00070001c00070002c003b001840005000a40007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2391 : Span 17 2391 2519 := by
  apply block (n := 128) (bits := 0x4cc001f0004400070001c000d0001400050002c004f0001c00070007400050038c00130030400070001c000b0005c001f00694000d0001c00ef00094002b0003400250002c00070001c00610004c000500034006d0001c00490025c000b001240017000f400070001c003500224000d0019c00070001c0011001ac063d00014000d0018400070001c019900034000b0001400070001c0007000ac002b0004400650004c00070002c000d0001400590034c00a30001c00070010c001f0019c000b0001c0007000340017000a400130001400070001c00070002c0025000f4001d0009400070001c001f00044003d00274000b0001c00070004c002b0005c002b0003400070001c025f0002c000d000bc00110001c00070028c001f00014000d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2519 : Span 17 2519 2647 := by
  apply block (n := 128) (bits := 0x3400050001400470002c000700094067f0003400430004c00110001c00290007c000b000d400610001c00070001c000d00014000500074001f0001c00590004400130001400050001c00070003401150007c000b0022c00890001c00070003400250028c00110001c00070002c0095000f4000500454001d0001c00070005c003d0013c000b0003400070004400b300184000d0030400130001c00350002c00050037c000d0011c00070010c009d003ec001100094000b0001c0007000ec02dd00034001f0001c00070001c000d0002c00f10012400290001c000700194000d003c403130005c00070014c00130031c002f00014010d0001c001d0003400110002c00ad0016400070007c00bf000340005000d400070001c000b00b740083) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2647 : Span 17 2647 2775 := by
  apply block (n := 128) (bits := 0x1c0007000f400110001400130003400070001c00a300314000b002cc00070001c0007000140005000a4000d0004400070002c00170004c002b00094008b0001c001f00224006700034000b0001c0007000740011000d400430003400070001c00130002c000d0005c002f0027400070001c000500014000d00044000b0001c00070003400290007c007f0004c0007003a4001d0002c002b000ac00170001c000d00014004900014006d0012400070001c00c10039400130001400070001c000700014004f0002c000d0001c00070005c0005000740061001ac000d0001c000b0004c0043000340005001c400070037c004f01834002b0002c00070001c000700574001700014003d0001c000700184000b00044000d0020c00650001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2775 : Span 17 2775 2903 := by
  apply block (n := 128) (bits := 0x4c003d0001c0025000340005001c4000b0001c0007001ac00df0004400170030400070001c000d0002c00130063400890019c00070001c00ad0001401190014c000b0001c01150034c001f000bc000d0005c00070004c010f0002c00050022c000d0001c003b0004400050007400050001c00070001c001f00184003d0003400130001c0017000d4000d0002c00110007c0007000ac01010043c000d005bc00070001c000b00034001f0004c001d0001c000700044002f0003400fb0002c00b50001c00070001400050003400670001c0007001b4000b0043400110052c00970001c000700014000d000ec00170002c000700034002b000ac00530001400350001c00f100034000b0001400710001c00070001c003d002d400670007c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_2903 : Span 17 2903 3031 := by
  apply block (n := 128) (bits := 0xf4000500034000b0001c008b0007c003d0001400f10001c00070022400610002c000d008ec00070001c00a7000940011000ac000d0001c00070005c004300034003500014001d0001c00130001400050002c001f00044000700124000d0001400490001400070001c000b0007c00170001400050004c00070003400110001400250002c00ef0001c000700034007f000ac002b0001c00070007c000b001b400130004400530001c00070025c007f00194001f0002c0007000d402770001400610001400e90001c00110004c000b0031c000d0009400070001c002500034001f0001400070001c00470001401330003400e5000ac0007000a4000d0103c000b000ec002f0001c00070005c000d0027400bf0001c00070002c00430013c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3031 : Span 17 3031 3159 := by
  apply block (n := 128) (bits := 0x3406cd0046400890019400590001c0007000bc00130002c00050001c00070007400050005c004f0011c00610001c000b00124006d0043c00490003400070004c000500044000d0002c00290001c0053001c40025002cc000d0001c00070001c000b0037c00050001400110001c0007001fc00350003400970002c00070001c000d002fc00050003400070001c000700044000b0004c00a30001c00070001c002500074000d0009400070001c00c10003400050001400110001c00070001c001300034000b003ec00470001c000d0007c00d30016400490013c00070002c010700014001d000bc001f0001c0065000ac002b0005c000b0001c00070001c000500254001100184000d0001c00430002c00b5000340013000ec00070001c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3159 : Span 17 3159 3287 := by
  apply block (n := 128) (bits := 0x1c00070034c000d0004c00110002c00070001c00070010c000d0030400050007c0007000ec000b00014003d000ac00070001c001300034001f0007400050002c00070025c00650028c00130007c00070001c000d000a4000b0001400050004c000700164001f0010c01cf005d400070001c00710005c009700094001d0004400070001c00e500014000b000ac000d0001c007f0013c00050003401f30001c00070002c00110012400170003400490001c00290004c000d0010c000b0007400070001c001f00094000d0004400250001c00950002c00050007c00670005c00070001c00e3000340005004cc000b0001c00110029c02f5003a400050020c00070001c000d0002c00050004c00070001c00170022c000d000440025000d40007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3287 : Span 17 3287 3415 := by
  apply block (n := 128) (bits := 0x94000d0002c00070001c00e900494009700014000d0001c000700014000b0004400b50001c00070004c0017000ac06f10003400070001c003d000ec000d0046c002f0001c00070001c00e500094000b0013c00130001c00070010c00050005c00290001c00070002c000500034001f0001400070001c0007002d401e70004c000b00194000700274000d000ac002b0001400110001c001d0002c00a7004340025002540007000340013000bc00df0031c000b0001c0061000440059000a4003b000f400070005c00050002c001f0041c00fb0001c003500074011b0001400110003400070001c0005000ac002b000ac00430001c00830001400170002c000d0001c000700044000500034000500b7400070001c000b00014001d00034006d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3415 : Span 17 3415 3543 := by
  apply block (n := 128) (bits := 0x1400b50003400430014c000700044000d001ac000b0019c00350001c0013000940061000bc0025000ac00070002c001d0007c0011000f400070001c00070003400050029c000b0004c00070010c0005000ec006d0003400070001c00490002c00050019c013d000340007000a4013700074001300014000b0001c001700664001100274000d002fc00070001c002f0002c004300b8c007f0001c00070004c000500034001f0004400070001c000d0005c001d001b400710001c00070007c000d0002c00530009400070001c0011000f400ef01bf4003b0001c000b00034003d0022c00170001c0007000ac01190020c00050002c00070001c000d00184008900124001f0001c00070011c000b0001400050016400070001c00110007c0013) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3543 : Span 17 3543 3671 := by
  apply block (n := 128) (bits := 0x1c011b00274002f00074000b0001c00070004c0005003040065000a400b30001c00110002c002b0003400050001c00070005c00490001400050007c000b0001c006b00254000d00044001d0001c00070001c003d0002c000d014a400070001c00070003400170004c00050001c0007000bc0005000340029001fc004f0001c000d00014002b0002c002b0007400070040400130004400050005c00670001c000b00164000500014000d0001c00070001c00050001400050002c000d0001c0107000d400050007c008b0028c00070001c000b000a4004300034002f0001c006d0004400ad0009400130002c00070001c00050007c000d0037c00070001c00070005c000b0001400110031400070007400050003404ff0001400070001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3671 : Span 17 3671 3799 := by
  apply block (n := 128) (bits := 0x274000b0001c000d0001400490001400110001c00070001c00250002c00050009400df0001c002900014004700014000d0004c000700044004f00014041b00014000d0001c00070001400050002c00170001c00070019401a5003c4001100034003d0001c000b0001400f10009400c5001ac00070001c0139003c4000d0002c00070001c002b0004c001f00014000d0031c00070001c000b00034007f004e400070001c0007000740011002d400610002c000700464000d00094007f000bc00250001c000700094000b0011c00c70004400070003400890045401250004c00290001c0007000ac001d0005c00050001c0007000d40011003bc000b0003400070001c003b000140013001b400a70003400070002c001f0013c00bf000440017) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3799 : Span 17 3799 3927 := by
  apply block (n := 128) (bits := 0x14000d0005c001f0001c004700034003b0002c00d30001c00070001c007100034002b0004400130001c000b0028c0005000a400b5000bc00070001c000d0007400050002c00070001c00110007c000d0004c00050001c000700034000b000f400970043400070001c00070005c003d0004400e90002c00070001c00130014c001d000ac00070001c0059002fc000b00014001f0003400070001c0005001fc00170001400c10001c00070011c00350041c000d0029c00070001c004300044000b0007400e50001c0007002cc00050003400130005c00070002c00830052c00250003400110001c00fb000a4000d00014000b001840007000f401e70004c000d0010c001d0001c00170002c0067000140005004dc00070001c003b001c4001f) (extra := [])
  · simp
  · decide +kernel

theorem blk17_3927 : Span 17 3927 4055 := by
  apply block (n := 128) (bits := 0x1c003d0054406d30002c00070001c001f0004400b50010c001d000340007000ac000b011a4003b0014c00070001c00070001400050013c000d0002c0007001c400050003400130001400070001c000700014000b0003400b30007400070004400970013c0025000d4006d0001c00070004c000d0001400050001c00070022c002b000bc000b0049400170001c00070003400050025c0061000a400070002c007f0027400050001401150001c000d0043c00130007c000b0009400070005c000d0030400050004c00070001c00070002c00110020c000d0001c00070007400350007c00530046c000b0001c002f0001400130031400290004400070001c00430002c00490003400070001c00250007c00c700094004f0001c00070004c0011) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4055 : Span 17 4055 4183 := by
  apply block (n := 128) (bits := 0x2c00070029c00050010c0017001ac00130001c000700034000b000ac002b0013c0007003bc001100194008b0025c00070001c000d0012400250004c003b0005c00070001c010d000a4000b0004400070001c00070001400c50010c000d0007c00070002c00130034c00df0011c000d0001c001100074001f0034c000b000ac00070001c002500014003d0003400530001c00070002c013700044025f0001c0007001fc001f0005c000d00574000b0001c013300034001d0037c00130001c0007000ec00050002c00e30001400830001c004f002b40095000340017002d400070001c000d0004400050007c00070001c0007003ec000d0002c00050001c000700034001f0001400050001400110001c000b000f40005004e400050001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4183 : Span 17 4183 4311 := by
  apply block (n := 128) (bits := 0x16400050004c00070001c002500074000b0003400110001c0007000ac00e500274001f0001c00070002c006d0025c000d0019c01250001c005300044006b00544000b004640007000bc00a300034001d0001400290001c00070002c00170009400110001c00070007c000d00cac00ad00014000b0001c000700454002b000ac001f001c400070003400050002c004f0005c00430001c003d000340005003c400c10001c000700254011b0009400110004c00250001c00df00094004f0002c006d0003400070020c0059000d400670043c001d0001c000b000ec0013000ac000d0001c00070001c00050018400470002c00070001c00070005c00110003400250001c00070004c000b0001400290003400070001c000700014000d000bc0005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4311 : Span 17 4311 4439 := by
  apply block (n := 128) (bits := 0x1400110145c000b002b400070003400050005c0005000ac002b0001c00670002c00050004c00050004400070011c000500094008b00034000b0001c0007004cc016f0007c00170003400070001c00110002c000d0018400590001c0007000a400a300014000d0001c0007001ac008b0007c00050004400950001c00070009400050002c00250001c00070001c000d0041c00b3000bc01390001c000b0014c000d001940013001fc0007000740017004cc000d0002c001f0001c00290003400830004400050001c00070001c000b0004c00250001400070001c000d0031400d30005c001f0002c0007001b4001d000ec00c70001400070001c00130007c000b00014000d0019c00070038c00050004400c100014000d0001c00970010c003d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4439 : Span 17 4439 4567 := by
  apply block (n := 128) (bits := 0x1c001d00094004f000340119000a400070028c000d0002c00130022c00070001c00070034c000d000f400e30001c00070001c001f0034c000d0099400110001c00c50003400050002c01150001c00070031c00050019c00250039400890001c000b00044014b0012400290046c00070001c000d0029c002b0002c00070001c003b00014001d0001400110054400070001c000b0001400170004c000d0001c0007000f4002500034007f0002c000700044003d001b400350003400070001c001f000f4000b0007400430005c0007003c403e500184000d000ac00070001c0065000bc00050025c01670001c00070004c016100034000b00094015d0001c00170037c00530007c001d004f400070002c000d00014006d0001400130001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4567 : Span 17 4567 4695 := by
  apply block (n := 128) (bits := 0xb14008b0001c006100014010d0002c000d000ec0007004e4001700014001d00394000d0001c000b0028c00110003404450001c0007000f4001300014001f0002c00070001c000700224006d0005c00050004400070001c000b000bc000d0007400070001c000700034004300014000d0002c0007000a400110003400050009400170001c000700404000b0003400130001c0007002fc000d010b400c100044001d0001c000700014000d001fc00530001c00070003402650004c000b00274003d0001c001100034001f001ac00a30001c00070002c002b0009400670012400070001c00130025c001700044000b0003400070001c001f00014000d010fc00070001c00070002c0059003ec000d0004c00070001c020b0003400610005c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4695 : Span 17 4695 4823 := by
  apply block (n := 128) (bits := 0x3400130002c00bf0001c007100cf40049000ac002b00584000700454000b002d400e9000a400070001c00350004c011b0013c00890002c000700034002f000440115000f4001f0001c000700184000b00094003d0001c00070001c0043002b400050003400110001c00170038c0047000ac002b00034000700074009d0025c000b0004c00070001c00d300044007f00014000d0001c00070002c00d30005c0005000d400250001c00070020c001300034000b0012400070001c001d000f401370003400070001c00070002c000d005d40017000ac0007000440005000a4000d003c4000b0001c00070003401330018400f10010c000700094006b0002c0011003c400130001c000d001c400c10011c002f0014c00070007c003500f1c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4823 : Span 17 4823 4951 := by
  apply block (n := 128) (bits := 0x1c00530001400110007c00070001c002b00074000b0019c000d0001c00070005c00130009400590001400c50001c00290031c026b00034006b002740007000ec000d006c4000b0003400970001c001f000f4000d000140199002cc00070002c003d0019c016f0007c00070001c000700034002b0037c000b0004400070001c00050003401010005c002f0001c000d0002c00610007400ef0001c00070001c00110004c008300014000b0001c0125001fc00650046c015b0001c00070014c00050002c003b00044000d0001c0013000ac002b000d4001d0001c00070001c00050001403730003400290001c00110005c000d0002c01510004c0007005ec0067005d4000d0001400070001c000b00034025f0004400fb0007400070001c0025) (extra := [])
  · simp
  · decide +kernel

theorem blk17_4951 : Span 17 4951 5079 := by
  apply block (n := 128) (bits := 0x3ec00070001c00050005c000b000ac00070001c000d0004c00050004400050001c00070002c000d0043c001f0007400470001c000700184038b000a4000b0001c0007004dc00a300b8c002500014000d0001c00070002c001f00034004f000f4000700124000500044010f00034000b0001c000700014000d004cc06850016400070001c001f0002c000d0001400110001c0007000340013002fc000d0007c00070001c00170003402830028c00e30001c007f0004401390002c05d10001c00070004c000d0001400b5001b400070001c000b00394002f0005c00110001c000700034001f00014003d0002c00130001c001d000a400050009400050001c000700044000b000d400490003400170001c0007003c400c70004c00ad0002c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5079 : Span 17 5079 5207 := by
  apply block (n := 128) (bits := 0x1b4000b00304000700044001300164000d0014c00f10001c004f0002c002500014000d0001c00070001c0005000340011016b4000b0001c016700124000500544004900184000700074000d0002c002f002d400070001c00070005c01610001400130001c0007000340025000ac002b0009400070001c015d0052c00110002c00050040400070019c001d0004c00170003400070001c000b0039401a50013c00050003400070007c00b500254000d0002c00c70001c0013000bc0119003bc000d0005c00070001c000b00074002b000ac00070001c00590022c00050003400490002c00070001c000d00014001f00044003b0001c00170013c000b0082c00290001c00070001c00b30001400130001400070001c001100034009d0010c0061) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5207 : Span 17 5207 5335 := by
  apply block (n := 128) (bits := 0x4c0035000140133000ac00070001c00170002c00c50003400070001c001100664001d0007c00430003400070001c0005000bc000d004e400070001c00070063400050002c000d0043c00070001c00ad000a400050004c00070001c000b0001400050003400590001c00070001c000d0001400670002c00170001c009500014000d000ec00650013c0007005bc000b000440071002cc00250001c002f00034000500014001d0002c00070004c00290007c00a30013c00110001c000d0010c000b001840005001ac0007000ac000d0025c02830001400130001c000700044001700014000d0007400070009400050038c000b000f4000d0001c000700014017f0004c0011000bc00070002c004f0007c00e50003400070001c017500014000d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5335 : Span 17 5335 5463 := by
  apply block (n := 128) (bits := 0x1c0007001ac000d0002c00110001c00070001c002f0009400430001400070001c000b0003400f10001401a50005c0007000440035003c400050002c001d0001c000d0013c001f0001400130025400070041c000b001b400110007c00290001c001700094002b000ac00250002c00070011c001f0004c003d00014000d0001c010100464000b000f400830001c00070001c00c10005c009d0003400070001c0013002d400110022c0005000d400070010c0005001c4000b0007c00070001c001d001940025000ac00170004400070002c001f00034011b001fc00070001c00070022c00ef00034000b0001c00070001c000d0001400130019c00b50001c001f0002c00890001400610037c000700034002500724002900044000b0001c003b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5463 : Span 17 5463 5591 := by
  apply block (n := 128) (bits := 0x2c000d0001c00070007c00290003400bf005d400070005c000b0019400950003400070001c010f00014003b0013c00050002c00070007c000500184000d0004c00070001c00110019c000b00164000d0011c000700274001d00034004300124002f0001c002b000a400130004400050059c00070001c000d0028c000b0005c006d0001c00070014c000d00014008b0009400070002c00250007400970001400070001c00070029c01510052c000b000ec00070001c021d00044007f003a400130001c00290002c002b000bc000500034000700434007100014001d000d4000b0001c00250005c00430004c000d0022400070001c00050002c00050001400650001c000700044001f0003402770001c00070001c001300014001700074003d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5591 : Span 17 5591 5719 := by
  apply block (n := 128) (bits := 0x5c002b004f400070001c00b500044000b0007c009d000a400070003400c1000d4018d0001400070001c00a30003400c70007400110001c00070001c00490007c000b000bc00070001c01190001400a70038c017b0003400070002c00250004c000d0009400070001c00e5004dc004f00304000b0022c00070001c008300404001100014001f0001c00130002c000500034003d0010c00070046c00170007c0005000f4000b0001c0007001b4000d00094016f0004c00070001c00050002c000d000ac002b0001c00070003400110005c00470001c00070001c00890003400130012400070001c000d0061400530002c0005000440007001c4000d004e400d3005fc00170001c000b0004c006d000d4001f005ec0007000bc0011000f40005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5719 : Span 17 5719 5847 := by
  apply block (n := 128) (bits := 0xac001f0043c000b00d54001d0001c00ef0011c0049000340005001c400070002c001100184002f0004c004f0001c00070034c000d00094000b0001c0007002b400430034c000d0004400070001c00070002c00130034c003b0001c00070001c002b00034015d0025c000b0001c000d0001400050020c00050001c00070004c000d0002c00170010c00250001c001d000bc006b0004400530001c00070001c003d002fc00050007c000d0001c0007000f400470002c010d0005c00070001c007f000ac002b0003400350001c000b00074000d0004c006d0001c000700094007f00044000d0002c00070001c00170003400e900014000d0001c000700164000b0003400050019c00110001c000700254001d0031c00050002c00070001c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5847 : Span 17 5847 5975 := by
  apply block (n := 128) (bits := 0x25c0007003a4001700094001f0001400110001c00bf0002c00050072400130001c00070001c001d0010c0175000a4000b0001c003d00044001f0005c00710001c00070022c00050002c00050003400070001c0007004e4000d0097c0011000ac00070001c000500074000d0013c00170001c00130003400050002c01010045400070004400050003400290016400070001c000b00014001f0013c074b0004c00070005c000d0039400110002c00070001c0089002d4000d000140005000f4000700034000b0013c00130010c00070001c006500034001700014016f0002c00070001c010f000a401610007400070001c00670004c000b0046c0035000340007001b4002500d6c000d0005c00610001c004300544015d0029c000d000440007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_5975 : Span 17 5975 6103 := by
  apply block (n := 128) (bits := 0x74000d0063400070001c00050002c00c70004c001f0001c00070016400050003404ff0004400070001c000d003ec0025000f400070001c00290001400130002c001d0001c0007000340011000140005000f400070001c000b0007c002b001c400490001c00070004c00050010c00490002c00470001c00610001401a30109c01250003400070001c000b0005c01990001400130001c001100434013d00224000d0002c00070014c00d30003400a300254009d0001c00070007c000b0003400170001c00070001c00df000f4001f0003400070001c0025005bc000d0009401850001c00070007c001300014000b0027400290001c00070003400ad01444001f0001c00070002c004f0004400490019401370001c000d00014006100304000b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6103 : Span 17 6103 6231 := by
  apply block (n := 128) (bits := 0x1b400250002c00130003400070005c000500044000d000ec00070001c000b0046c010700014000d0001c00070001c006b0004c009d0002c00110001c00070012400170003400490001c00070001c000b0014c00470009400070001c001300044000d0007c02dd0002c00070001c00350027400590005c00070001c000700034000b0001400110004c00070001c0005000340223002b400b30001c000d000740029000bc0043002fc000700044000d00094000b0057400070001c002b00184014b0007c004f001fc00070002c00050066400110038c000d0001c00070004c001d00034000b000d400070001c00970007c004f0003400430001c00070002c000d00014010f0001c00070001c002f00014000d00644000b0001c0007000ac0011) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6231 : Span 17 6231 6359 := by
  apply block (n := 128) (bits := 0x1c0059000340005005ec00430001c0007004f4000b0012400bf000bc00070001c000d002cc00110009400170002c00070001c00470007400fb0001400070001c0007005d4000b00014000d0004400070004c00c7000ac002b0020c000d0001c00070001400670003400050007c00070001c001100224000b0003400130001c004f00094002f000140005001b400070002c0017004dc000d0004400070001c0035001c400650004c000b000a400070001c001f0003400530007400490001c00110002c00050005c007f00164000700094000d0011c002500014000b0001c00070059c015b0004400430001c00070003400050002c01390007c00170001c00070003400610013c00290001c00070034c001f0037c0005000d4002b0001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6359 : Span 17 6359 6487 := by
  apply block (n := 128) (bits := 0x3400670001c0007006dc000b006c4001d0041c00070052c00050004c000d0045400950001c000700034009d0068c001f0001c00070001c02f500034000b0001400070001c00130005c00050003400250007400070002c000d000a4001f0001400110001c0007000bc003d003a4000b0004c0007000340101000f400170046c00070001c00970002c004300124006b0001c00070001c01c900124001300034000b0001c0007001840025001fc00110003400070011c00290002c001f003c400070001c00710004c003b001fc000d0001c00070004401b700034004300cac00070001c001700014001f0002c00050013c0007000f400250082c001100034016f0001c000b005fc000d0001400050001c0007000a4001d0005c008b0002c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6487 : Span 17 6487 6615 := by
  apply block (n := 128) (bits := 0x14000b0001400070001c00530003400130018400350056c00070002c00970007c00250003400070001c001d0001400050005c000b0003400070004c00e500014000d003ec00070001c002f0002c00110025c000d0001c0007000ec01b700434000500124000b0001c00490007401af0003402410004400070001c01330002c006d003bc00c10001c01a5000d4000d0004c015d0011c00070005c0011009ac000d0001400070001c000700034001d0002c0059000ac00070001c0013001ac01f300044001f0001c000b00acc00170009400b30031c00070029c000d0007c003b0002c00070001c0011002b401910007400c50001c00070001c000b0004c00050005c000d0001c018d0007c038b0004400130002c00070001c0115000940029) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6615 : Span 17 6615 6743 := by
  apply block (n := 128) (bits := 0x1c01070004c0005001c400070001c00070002c000d0004400050005c000700184000500014000d0010c000b0001c00130003400c70001400890001c00070001c001f0002c001d0009400070001c000d000ac002b0031400610004c0007002cc000d0004400050013c00070001c0007000a400670002c00650001c00070001c00a70005c001300074000d0001c000b0027400a300034002f0001c00070001c00e90009400050002c013d0001c000700044002b0007c00170034c0007000d4000b00184000d00014001d0001c001f001fc03c7005ec00110002c00070001c00f100034015100124008b0001c006b00094000b00034003b0001c000700044000d000bc00050004c00710001c006d000f4000d0007c0047002d40007000340017) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6743 : Span 17 6743 6871 := by
  apply block (n := 128) (bits := 0xd4000700044038b0002c000500014000d0001c00070001400490009401990007400070004c00050029c00110003400070001c00070001400170002c00050020c00070028c0005002d4000d000ac00130001c000b0011c0005006dc000d0001c00070001c00610003400050002c00250001c00070009400110004c00290001c00070001c000b000ec011900274014b0001c003d0022c000d0016400050002c00070003400130001400ef0019c00070001c004300194000b0001400250012400070009400110046c01850003400070001c007f0005c001f000a400050003400070001c001d0079c000b0004400070001c00070001400470010c000d0001c00070002c001f0003400170022c003b0001c001100304002500034000b0007c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6871 : Span 17 6871 6999 := by
  apply block (n := 128) (bits := 0x2c0005006bc00070001c000d0007c00890001400070001c000b0103c000d004f400170001c00070003400290054400050002c00070001c00830007400050004400250004c00070001c000b000ac002b00034001f0001c0007001ac002f0010c00050002c00070001c015b001b400130057401010001c000700014000b00014000d0001c0007000a40017000440025000f4004f0001c00070004c01c100034003d0001c000700494003500184000b002fc00110001c008b004cc000d0005c01b10001c00070002c000500014000d0001400df0001c00470003400c500014000b0057400070001c00250063400050004c00170001c000d0002c0005000140011003c400070001c000d0025c00b3000ac000b0001c01390013c00130001400d3) (extra := [])
  · simp
  · decide +kernel

theorem blk17_6999 : Span 17 6999 7127 := by
  apply block (n := 128) (bits := 0x10c00f100014000d0027400070004c000b00034001d0007c00070001c0007005ec00bf0003404270002c000700044003b0020c0067000a400130001c00070005c000b0007c00430001c00070001c004f0046400110007400070001c001f0003400250004c004900094000700124007100034000b005d400070001c000d0001400590001400950001c00070002c001300014002900014001d0001c00070022c00110007c000b0005c0007000ac003d0028c0301000ec000d0001c00250002c00050003400050004400070001c0005003bc000500034000b0001c00170010c000d0045400130014c00070072400110002c000d0001400070001c00070003400050013c000d0001c00070001c002b0003400490004400a30001c001d0019c00df) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7127 : Span 17 7127 7255 := by
  apply block (n := 128) (bits := 0x1c000d00274000b00014004f0001c00070001c000d0001400050004400350001c002f0018400b30005c00830004c0007000f4002500014000b00094000d0001c001100124003b000ac002b0001c00070002c01250025400130003400170001c000700014001f00044000b0019c0007000740517002b4000d00544010f0001c00070002c008b001940043000bc00070005c001f0003400470029c000b0001c00070025c000500034002b0007c00070001c000d0002c0133001ac003d0001c0007001b400170028c0745000ec00070003400b50001400970004c00110001c00070009400050002c00490001c00070001c001f00074002f0005c00290001c000b0004400130052c00e9000340007003040005003c4000d0002c00070001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7255 : Span 17 7255 7383 := by
  apply block (n := 128) (bits := 0x18400070001c010d0004404cf0009400ad0005c00070002c0119000340005006ec00130001c00950007c004300034000b006dc00070001c000d0014c0005000f400a70001c00170002c001d0004c0035006c40007000340067002d4003b00014000b0001c00fb0016401670022c001f0001c00070001c00130002c00110003400070001c00070007c000500074052f0003400070031c015100bbc000d0001401910001c0067000ac00290002c000d0068c00070007c013d0003400250056c00490001c000b000d400110003400130001c00070001c000d000bc007f0002c01610001c000700014000d00014006d00044000700394000b0004c001f0001400070001c0107000340025000ac00130002c00070010c00110011c00df000140007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7383 : Span 17 7383 7511 := by
  apply block (n := 128) (bits := 0x49400050003400070001c00070002c00e500db401390003400070038c00110034c006d00074000b0001c017b0009400170007c000d0013c00070025c01cd0002c00130004401c90001c0007000f4031300034008b0001c00070043c014b0007c00050005c001d0001c00110004c000d0002c003b0001c00070001c0005000140035001b400070001c000b0003401750004400df0001c00070001c010f0003400530002c002b0001c000d000140005001840005000a400070001c000b0007c00590004c00070001c00070005c000500014000d0002c00070001c002500044000500094000d0001c001d0007c000b00034026b002240007000d40005001fc00170003400110001c00070073c000d0001400290001c00070004c00050007c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7511 : Span 17 7511 7639 := by
  apply block (n := 128) (bits := 0x1c00050002c00250001400110001c011b0003400050020c00170001c00070001c001f0003400050027400070001c000d00044002f0002c00470007c000700074002b000ac00f10001400530001c000b000140061001ac0011000940007005740013000a4009d0002c000d0001c0049003ec045d0003400130001c000700044000b0045402d700034003b0001c00070037c000d0001400050002c0007000bc002b000ac000d0009400070001c002500034000b0005c00130001c00070001c00290003400050007c00070001c000700574004f0003400050011c00070001c000d0004c000b004dc00170001c00070001400110041c00710010c00070002c007f00094001d0014c002f0001c0013000ec000500124000b0004400070005c0005) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7639 : Span 17 7639 7767 := by
  apply block (n := 128) (bits := 0x4c00070001c00970001400050003400830001c000b000bc001d000ec000500044000700274002500d54000d0002c00070001c00070005c010f00014000d000ac00070007c000b0003400050039400070001c00430004c003d0007400e30002c00070001c000d000f400170004400290001c00d30031c000b0064401e70001c000700034006b00094001f002d400070001c001100034006500184001d0005c00070059c004300164000b0004c00c50001c00a700014001f0004400050003400070002c000500994000d000a401990001c0017000940013001b4000b000740007001fc0035000340095000bc00070001c003d0002c00e50003400a30001c00070004c000d00044000500434000b0001c015b0013c000d001c400050001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7767 : Span 17 7767 7895 := by
  apply block (n := 128) (bits := 0x94006700184000700034000b0004400050031400b50001c00070003400290004c00050002c00070001c00bf005440005000ec00110001c0007001c4000b000ac006d0003400070001c00130007c000d006bc00170001c01cf00044046900014000d000bc0007003c4013700034000b0001400070001c016f000a400fb000340011003a400070002c000d0010c013900034001f0001c01c10011c000d000ac000b001b400070004402950028c000d0069400070001c001d0002c001700014001f0012400070001c00490004c00110013c000b0001c000d0007c00df0010c00610001c00070001c000d0002c00050005c01330001c0013000740025000ac002b0001c00070001c008b000140005002cc000d0001c00350018400110002c001f) (extra := [])
  · simp
  · decide +kernel

theorem blk17_7895 : Span 17 7895 8023 := by
  apply block (n := 128) (bits := 0x9ac000b00034004f0005c000700074001f0018400130043c00070001c000700094000d000140025000a4000700194040900014000b0001400430001c00170003400050056c002f0004400070002c001d0003400130007c00350001c000d0013c000500014000b0001c00070001c00110005c00250079c00070001c00070002c0025000f400290001c00070013c005900074003d00044000b0001c001f0038c00490022400170061400070001c015d0002c00050003400070001c001100014001300724013d0001c00070001c0025000d4000d0009400670001c00070003400050002c006b001fc00070004c010d0003400050046c00c70001c000b000ac002b00034009d0030400070001c000d005fc00650002c00130001c002f000f4000d) (extra := [])
  · simp
  · decide +kernel

theorem blk17_8023 : Span 17 8023 8151 := by
  apply block (n := 128) (bits := 0x1c006d00014003d0004c000d0028c00070002c0005000f4001f0013c000d0001c006b00454001700074000b0001c00070001c001300044002b0003400070001c00070002c000d0013c01150009400070001c01910031c000d0005c000b0001c00070003400b500014001d0001c00070012400c10002c001f0049400070001c000700044009d003ec00130025c0007000a4000d0066400c5000ac00070001c002500acc001f0002c00110007400070003400050004c00e90001400ad0001c000b0005c00050001400610001c000700044001f0041c008b0002c01670001c001300014003b00164007f0003400070001c000b000940011001b4002b0001c0007000d4001f00014000d0002c00070019c008b001ac00490007c003d0001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_8151 : Span 17 8151 8279 := by
  apply block (n := 128) (bits := 0x14001d0001c00070002c002f0003400170001c00070001c000d0046c004300094000b0001c00070004c0095001b400bf0001c000700034002b0002c0005000a4017b0001c00b50012400110057400df001ac0007002b40097006dc01a50019c00070001c00070007c00050002c00ef000340007000bc001700224000d0004c009d0001c000b00994004f0025c000d004640007006c400110003400290002c00710001c000700194001300034001f0001c00070010c000b0001400350004401750001c000700074000d0029c00250002c00070004c00610001400470001400170001c001100034000b001fc00490001c00070007c002b000a4003b0001400130001c000d0010c001d00044001f004dc00070005c000d000f4000b0020c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk17_8279 : Span 17 8279 8337 := by
  apply block (n := 58) (bits := 0x4c001d005ec00070001c000700044000b00014000d0001c00070001c0047001240005000bc000d0001c00130012400590003400110001c00070001c038b00014000b0003400650001c0007003a400250001401750004c00070002c00050005c000d0030400290001c01af00034007f002d4000b0001c00070001c008b000340011) (extra := [])
  · simp
  · decide +kernel

theorem span17 : Span 17 87 8337 :=
  (join (join (join (join (join (join blk17_87 blk17_215) (join blk17_343 blk17_471)) (join (join blk17_599 blk17_727) (join blk17_855 blk17_983))) (join (join (join blk17_1111 blk17_1239) (join blk17_1367 blk17_1495)) (join (join blk17_1623 blk17_1751) (join blk17_1879 blk17_2007)))) (join (join (join (join blk17_2135 blk17_2263) (join blk17_2391 blk17_2519)) (join (join blk17_2647 blk17_2775) (join blk17_2903 blk17_3031))) (join (join (join blk17_3159 blk17_3287) (join blk17_3415 blk17_3543)) (join (join blk17_3671 blk17_3799) (join blk17_3927 blk17_4055))))) (join (join (join (join (join blk17_4183 blk17_4311) (join blk17_4439 blk17_4567)) (join (join blk17_4695 blk17_4823) (join blk17_4951 blk17_5079))) (join (join (join blk17_5207 blk17_5335) (join blk17_5463 blk17_5591)) (join (join blk17_5719 blk17_5847) (join blk17_5975 blk17_6103)))) (join (join (join (join blk17_6231 blk17_6359) (join blk17_6487 blk17_6615)) (join (join blk17_6743 blk17_6871) (join blk17_6999 blk17_7127))) (join (join (join blk17_7255 blk17_7383) (join blk17_7511 blk17_7639)) (join (join blk17_7767 blk17_7895) (join blk17_8023 (join blk17_8151 blk17_8279)))))))

set_option maxRecDepth 4096 in
theorem row2719 : Good 2719 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row4099 : Good 4099 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row6199 : Good 6199 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_87 : Span 19 87 215 := by
  apply block (n := 128) (bits := 0xbc000d0001c00070011c00130002c03b900000001f0001c0029000340017000340035000ec000700044000d0007c00250003400070001c00070028c000d0002c001f0007400070001c00670010c00110005c00490001c000b00034009d0003400130001c00070001c002f0003400610002c00070001c000d000f400250096404490009400070001c000b0004c02a10003400430001c002b000d4001100184001f0002c00070001c003b00074000d00000000d0001c00130005c000b0003402410004400070007400d300034001f0003400290001c00250010c000d0009400a30004c00070007c001100044000b0082c00070001c0007000ac002b00d54000d0001c00070002c001d0003400130004400350001c000700000043f00034000b) (extra := [2719, 4099, 6199])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row2719
    · exact row4099
    · exact row6199
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row7069 : Good 7069 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row7489 : Good 7489 :=
  row_sound (cs := [[181], [37], [37], [101], [37], [181]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row7759 : Good 7759 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row8719 : Good 8719 :=
  row_sound (cs := [[181], [37], [29], [181], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row8779 : Good 8779 :=
  row_sound (cs := [[41], [41], [29], [41], [73], [29]]) (by decide) (by decide +kernel)

theorem blk19_215 : Span 19 215 343 := by
  apply block (n := 128) (bits := 0x4c00250002c00170001c00070001c000d002d402770004400070001c000b004cc0709000a4000d0001c00070001c003d000ac002b0002c000d0001c00110010c00610014c00e50001c0007000bc000b005ec00350003400070001c000700074005900044007f0002c00070001c001700000000d0000000070001c000700034000b0019c0043000f400070001c0ed100034002b000ac00070001c000700a04001d0005c007f0001c00070004c000d00044000b00184002f0001c000700000003b0007c00710001c00070002c04690012400000004400110001c0007000a4003d00074000b0001c00070001c000d0007c000000034002b0001c00070002c00530004c00250003400070005c009700a34003d00274000b0001c00070010c000d) (extra := [7069, 7489, 7759, 8719, 8779])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row7069
    · exact row7489
    · exact row7759
    · exact row8719
    · exact row8779
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row11299 : Good 11299 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row11959 : Good 11959 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row13339 : Good 13339 :=
  row_sound (cs := [[109], [37], [37], [101], [37], [109]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row13789 : Good 13789 :=
  row_sound (cs := [[2203, 29], [109], [29], [101], [109], [29]]) (by decide) (by decide +kernel)

theorem blk19_343 : Span 19 343 471 := by
  apply block (n := 128) (bits := 0x1c004900044001100124003d000d400070001c000b000340000000f400070001c00070005c001f0009400110002c0007000ac000d03974001d0000000070001c000703824000b005d400130001c000700034001f0003400170009400070001c0007000340071001fc00470007c00070001c01a50004c000b0007400250001c00070009400350018400b50003400070002c002b000f4000d000bc00070001c001300000004f00124000b0001c00070001c001f00034001300164001d0001c00170002c001100034006b0004c000700094000d00000003b00034000b0001c000700074000d001c400290004400070001c002b0002c00130007c00070001c000700034002f0030400670011c00070010c00110003406fd0007400070001c000d) (extra := [11299, 11959, 13339, 13789])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row11299
    · exact row11959
    · exact row13339
    · exact row13789
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row15739 : Good 15739 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row16519 : Good 16519 :=
  row_sound (cs := [[821], [37], [29], [821], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_471 : Span 19 471 599 := by
  apply block (n := 128) (bits := 0x3400070001c006b000f4000b0005c006d0003400070001c00110022c000d0030400070001c0007000f40061000ac000d0001c00070001c001d000a4000b0004400170001c00070016400470003400250001c00070002c006700184001f00034004f0001c0011000ec000d00000000b001b400070005c0049006dc002f0012400070001c00070002c007f00044001f000ac00070004c002900034002504ae4000b0001c000d0000000170039401990001c00070001c00350002c001f0028c00130001c000700034014b00be400610001c00070001c001d0004400650005c000d0001c0007000bc001f0002c003b0001c0007000a40025001ac003d0003400110001c000b00184000d0027406d90014c00070013c001300074000d0002c0007) (extra := [15739, 16519])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row15739
    · exact row16519
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row17989 : Good 17989 :=
  row_sound (cs := [[61], [61], [], [61], [4357, 2179, 5], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row19009 : Good 19009 :=
  row_sound (cs := [[61], [61], [29], [61], [1933, 967], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row19309 : Good 19309 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row21589 : Good 21589 :=
  row_sound (cs := [[], [37], [37], [11801, 3], [37], [1009]]) (by decide) (by decide +kernel)

theorem blk19_599 : Span 19 599 727 := by
  apply block (n := 128) (bits := 0x184000b0004400110001c000700034000000f1c02e30001c00070002c004f00034002505644003d0001c000d00044002b00b74000b001ac00070001c008b0c42403f10019c00290001c00070002c00490007c00110012400070001c00430004c000d00cf4000b0001c0007001fc001d000d404090009400070004400250002c00650003400070001c0013001fc002b0019c00170001c00070001c006d00044000d000a400070001c00710020c00430002c000d0004c00070014c000000034003d00094001f0001c000b0011c01150013c00000001c00070001c000d0007c00130002c00890001c00350088c0011000ac001d0010c000700034000b0013c002900124003b0001c00070004c001d0063402ef0002c0007001940115000940000) (extra := [17989, 19009, 19309, 21589])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row17989
    · exact row19009
    · exact row19309
    · exact row21589
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row22039 : Good 22039 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row23929 : Good 23929 :=
  row_sound (cs := [[61], [61], [673], [61], [397], [61]]) (by decide) (by decide +kernel)

theorem blk19_727 : Span 19 727 855 := by
  apply block (n := 128) (bits := 0x1c02d700034001d0003400470001c003b0002c00170063400110004400070001c000d0022c000d0004c000b0001c005900034003d000a4000d0001c00070001c00110002c00610005c009d0001c0043000a4001300034074b0001c00070001c000d0014c006b0004400070001c000700194000d0002c01750001c00070003400000003402690007c001d0001c000b000340013000ec000d0001c00070001c001f000d400830002c00130001c00290005c00c7000440061000340007000f4000b008ec000d001b400670001c001f0022400490004c000d0002c00070001c04e10003400170010c00070001c002b00094000b0003400250016400070001c00130004400110003400070001c001d00000000d0007c002f0005c00070001c0053) (extra := [22039, 23929])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row22039
    · exact row23929
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row27259 : Good 27259 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row28729 : Good 28729 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_855 : Span 19 855 983 := by
  apply block (n := 128) (bits := 0xa400070003400110002c008b0014c00070001c00070003400670009400130001c0007000bc003b000ac002b0003400110001c00070027400000002c010f0003400070001c008b0004c001f0025400070001c000b00044000d004cc000d0001c00070007400170003400590002c00250001c00130009400a70003400110001c00070001c000b00164002b0011c002f0001c0007001ac000d0005c000d0002c000700044001d000000049000ec00650001c000700034000b000a400890001c0007000940061000340011000f400170001c000d000d4001f0010c00a30001c00070001c000d00074000b000ac00710001c006d0004c0097000bc004f0001c00070002c001f00c4c000d0022c000d0001c000700044001100034000b0007c0007) (extra := [27259, 28729])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row27259
    · exact row28729
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row29989 : Good 29989 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row30559 : Good 30559 :=
  row_sound (cs := [[61], [61], [1153], [61], [1153], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row32029 : Good 32029 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk19_983 : Span 19 983 1111 := by
  apply block (n := 128) (bits := 0x2c00f10013c00070001c00290007c00710004c00070001c000b0005c000d0029c000d0001c00070001c01390022c00610002c00430001c0007000340013000f400250004400070001c000b0003400170019c001f0001c000d00304000d000f400000002c00070004c00110011c02f5000bc00530001c00070010c000b0007400490005c0007000ac002b0028c003500044000d0001c00830007c00250003406d90001c000700224002900034000b0003400070001c00110031c000d0004c001d000ec00070002c003d0010c000d0000000070001c0007000f4002f00044000b0001c00070001c00130003400670009400070001c00970002c00000003400ad000740007000d4000d001840047001c4000b0001c000702af4000d001b40017) (extra := [29989, 30559, 32029])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row29989
    · exact row30559
    · exact row32029
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row34369 : Good 34369 :=
  row_sound (cs := [[61], [61], [1709], [61], [397], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row36919 : Good 36919 :=
  row_sound (cs := [[1249], [73], [29], [1249], [73], [29]]) (by decide) (by decide +kernel)

theorem blk19_1111 : Span 19 1111 1239 := by
  apply block (n := 128) (bits := 0x34006b0005c00130001c00070001c000b00000002500074000d0001c005300ea4002b000ac00430002c00070001c001f0004400110003400170001c00a30e8c4000b00194004f000d400070011c0259001b4000d002d400110001c0013000340025039c4000d0009400070005c005900034000b0018400070001c000700044001100034002b0004c00070002c000d0020c0089001fc00070001c00070025400170007c000b0001c00070003400610003400130009400070001c00250002c00350025c000d0001c000700044000d000a400000005c000b0001c001d0004c00b3009ac002b0003400070001c00470002c0011001ac00070001c000700124000d0007c000d0001c00070001c39a10009400df0022c00070001c0007000740013) (extra := [34369, 36919])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row34369
    · exact row36919
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row40429 : Good 40429 :=
  row_sound (cs := [[421], [181], [29], [101], [5653, 11], [29]]) (by decide) (by decide +kernel)

theorem blk19_1239 : Span 19 1239 1367 := by
  apply block (n := 128) (bits := 0x1c0035003c4000b00034001d0001c00070001c000d003040043001b400070001c0017000ac00130012400000011c00070003400ad000bc000b0009400070001c000700034001100044000d0001c00070002c00710005c001d0003400070001c000700d54001f00034000b0003400070001c001d0019c000d000d400130001c00650002c002b00094000d0001c00070001c001100034007f00074000b0001c002f0003400c50003405bf0007c00070010c000d0002c007f0004400610001c00070019c000d00164000d0001c00070001c001300124000d0007c00290001c001100034002b0002c00a70001c0007000ec0017000f4001d0028c008b0001c000b0010c003d000440133000bc000700254000d00094010d0002c00c10001c0007) (extra := [40429])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row40429
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row41539 : Good 41539 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row42409 : Good 42409 :=
  row_sound (cs := [[109], [109], [29], [101], [109], [29]]) (by decide) (by decide +kernel)

theorem blk19_1367 : Span 19 1367 1495 := by
  apply block (n := 128) (bits := 0x12400070001c004900314001700044000d0019c00070002c002f0004c002b000ac00070001c00610007c0e0900034000b0001c00070001c000d0046c01990005c00070001c00130002c000d00074000d0001c000700164001100044000d00184000b0001c009d00034008900034001f0004c0007001c4003d0002c0049000ac00110001c000d00304002900454001d0029c00070001c000d001fc00130013c00070001c00070004400a30002c00470001c00070007c0000001fc002500194000d0001c000b0004c00610003400110007400070001c00c70003400170002c00950001c0007000a400530082c002f0001c000700044000b00000000d1ae2400b50001c0007000ec002500694000d0002c00070001c30290003400110004c0059) (extra := [41539, 42409])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row41539
    · exact row42409
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row46099 : Good 46099 :=
  row_sound (cs := [[61], [61], [29], [61], [109], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row46399 : Good 46399 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row46549 : Good 46549 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

theorem blk19_1495 : Span 19 1495 1623 := by
  apply block (n := 128) (bits := 0x34062b0007c00070001c000d0002c0013000ec017b0019400070034c002b000ac001100274000b0001c00070009400b50007c00250031c00070004c006d0002c000d0010c000d0001c00670007400430003400290022400070013c00170007c009d0003400130001c00070018400110002c00c70001c00070001c0083000ac000d00124003d0001c000b0003400470004c00530004400070001c007f0003400000002c00070001c001d0000000590025400490001c00070001c000b0007c00a30000000170001c008b01b34000d000bc006d0002c0007000340025000d4002b0004400bf0001c000700074000b002b400290001c00070005c006500094003d00034001f0001c0011010fc004f000f400130003400070001c00b3000ec000b) (extra := [46099, 46399, 46549])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row46099
    · exact row46399
    · exact row46549
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row50989 : Good 50989 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

theorem blk19_1623 : Span 19 1623 1751 := by
  apply block (n := 128) (bits := 0x74000d0002c000d000f400070001c00110005c03350013c000d000ac0007000d4001f000340097000ec00070001c00130045402770002c05650007c00070001c000d000a40017000bc00e30001c000b005740065002fc00e90004c00070003400250057400c10002c00070001c00470028c00000020c000d0005c00070001c000b0004400130010c00ad0001c00c5007f4003d00dcc00350002c0007001fc0029000f4000d002cc00110001c00170004c000b00094000d001c400070001c006b00034001d0007c004f0001c00070004400df0003400a30001c0007000ac000d0005c000b0003400070001c00070196c000d0007c00110014c00070002c004900094000d0004c00070001c001f0003400350025c000b0001c0007000440043) (extra := [50989])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row50989
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row53239 : Good 53239 :=
  row_sound (cs := [[41], [41], [313], [41], [89], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row56239 : Good 56239 :=
  row_sound (cs := [[1249], [1117], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

theorem blk19_1751 : Span 19 1751 1879 := by
  apply block (n := 128) (bits := 0x1c00070001c003d0000000250003400070001c000b000f4002b0007400610003400070004400250010c002f0002c00170001c00b30007400491ea94000d000ec00070007c000b0003400110004400130001c00070018400e500034001d0002c00070005c000d003c400290003400830001c00070043c000b0004c002b0001c000700304004f00094001f0160400070001c00070003400110003400e90007400070014c001300034000b000a400070001c000d0030400c70007400670004400070002c003b001b400350005c00070001c0007000940049000ac000b0001c00070001c001100044001f00000000d0001c00070002c00250018400130001c00070029c009d00034002900034000b0001c00430025c001f00584003d0001c0007) (extra := [53239, 56239])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row53239
    · exact row56239
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row58699 : Good 58699 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_1879 : Span 19 1879 2007 := by
  apply block (n := 128) (bits := 0x9400490001c000700124000b000bc00ef0004400070001c00130003400e50007c00950002c00070001c0061001ac0047015dc00070001c000d00044000b000a4004f0004c00070001c000d0005c076d0003400250001c0007000a4006d00044000d0018400070020c01990010c000b00000000d0001c001d0007c003d0022c0017000d400070002c0abd0038c20b900034001f0001c00070004c000d000f4000b001fc00070009400a700044000d0049400070001c00290002c0493000f4000d0027400070001c05290003400650011c000b0001c00070007c003b000340097000bc00070001c000d0002c00590004c00070001c000700044001d001c4009d0001c000700034005300034013d073e400070001c00070003400130002c0011) (extra := [58699])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row58699
  · decide +kernel

theorem blk19_2007 : Span 19 2007 2135 := by
  apply block (n := 128) (bits := 0x44000b002240061000a400070004c001d000ac002b0003400070001c0007001c4000d006dc00110001c00070001c000d000f4000b0005c00130001c00350003400b50019c00df0001c00070002c001100034010f0007c00070001c006b0010c00830004c000b0001c0007000ec000d001840011000ac00c50001c00590002c009d0007c0049001b400070003400130019c001d00394000b0001c001f0005c008b001b4007f0001c00070025c000d0002c0053000d400070001c003d002740011000a4002f0003400070001c0025003a4001700074002b0001c00070013c00ad0002c000d0004400070001c003d00034003b0028c00430001c000b0003400250003400290005c00070019400110004c00c10002c001d0001c0007001b4000d) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row64399 : Good 64399 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row65899 : Good 65899 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row66499 : Good 66499 :=
  row_sound (cs := [[101], [101], [29], [101], [181], [29]]) (by decide) (by decide +kernel)

theorem blk19_2135 : Span 19 2135 2263 := by
  apply block (n := 128) (bits := 0x1c001300074000d0106400590001c00070002c001100034001f003ec00070001c00070003401c900164000b0004c00070001c000d003bc06d300044002f0001c00710002c001f0003424dd0003400070010c00170012400130020c000b0001c001100194060700000000d000740007000a4002b0002c0097002b400670001c00070004c0011000340101001ac00070011c000d0000000c70003400070001c00250010c000d0002c000d0001c00070001c006d01124000d000f400170001c000b000340355001fc003d0001c00070001c001f00044002b0002c00070001c000d15034000d000d400430007c00070005c000b0009400ad0003400110001c000700124001300000003b0002c00070001c002f00254000d0014c000d0001c004f) (extra := [64399, 65899, 66499])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row64399
    · exact row65899
    · exact row66499
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row68239 : Good 68239 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row68449 : Good 68449 :=
  row_sound (cs := [[41], [41], [73], [41], [73], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70879 : Good 70879 :=
  row_sound (cs := [[241], [37], [29], [241], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70969 : Good 70969 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_2263 : Span 19 2263 2391 := by
  apply block (n := 128) (bits := 0x17ec00110001c00530002c1ce100034002b0001c00070001c000d000f400c100094000b0001c000700044000d00124000d0001c00070001c00000002c00170000000070001c001d0003400890004c00110001c00070028c00f100184003d01ab400070001c000d0007c01390002c002b0005c00070004400130009400290003400070001c000b00074002f003c4000d0037c00070001c0029000ec00110002c000d0001c001700584007f00034001f0001c00070019c000b00034006b0003401070001c000700094001d006dc00130002c00070001c003d0005c000d001b400070001c009500034000b002d400bf0001c00070007c00000003402590031400070001c00e900000004f0007400170004400070001c000d000d4000b14fd4003b) (extra := [68239, 68449, 70879, 70969])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row68239
    · exact row68449
    · exact row70879
    · exact row70969
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row73009 : Good 73009 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk19_2391 : Span 19 2391 2519 := by
  apply block (n := 128) (bits := 0x2c002f0019c00a30001c0049000ac0097001b4000d0004400070022c017500074000d00094000d0001c001f0018406c50002c014b0010c00070001c00110009400130003400250001c000b0020c000d0011c023b0001c00070005c00ef002fc000d0002c00070001c00070004c002b0007c00b50001c00070001c000b0003400490003400710001c0011001fc00170034c00250002c000700094000d0007c00610007400070001c0007001fc000b0004400110025400070003400590003400000004c00070001c0007000340043000ac00350001c00070001c00c700194000b00034001d0001c0007001ac001301d5c00470003400070002c001100044000d0057400070001c006d0007400c10038c000b0001c00070004c008b002cc009d) (extra := [73009])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row73009
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row75709 : Good 75709 :=
  row_sound (cs := [[61], [61], [29], [61], [349], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row78649 : Good 78649 :=
  row_sound (cs := [[181], [37], [37], [181], [37], [181]]) (by decide) (by decide +kernel)

theorem blk19_2519 : Span 19 2519 2647 := by
  apply block (n := 128) (bits := 0x1c008b00034001f000ac00130001c000b0009400350014c00250001c00070001c000d02bb4004f0002c00110001c00e30011c001f0004c000000074000700034000b0005c00830030400590001c002f00044004f00074003d0002c00070001c00131bf340025000f400a70001c000700acc000b0004c00110003400070001c00490019400950012400070001c000700ea40029005ec000d0001c000700044009d00034000b001c400b30001c007f0041c0373000340013000bc00070002c001f0028c0011000ec01150001c002b002b4000d00544000b0001c00070027400170004c000d0018400890001c00070002c003d0003401c90001c00070001c001d0003400350007c000b0001c000d0039400110005c00000001c00070001c010d) (extra := [75709, 78649])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row75709
    · exact row78649
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row80809 : Good 80809 :=
  row_sound (cs := [[41], [41], [29], [41], [1453], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row80989 : Good 80989 :=
  row_sound (cs := [[97], [97], [29], [97], [97], [29]]) (by decide) (by decide +kernel)

theorem blk19_2647 : Span 19 2647 2775 := by
  apply block (n := 128) (bits := 0x3400070037c000b000ac000d00094004f0001c001d0004400110010c000d0002c00070001c00290003400130005c00070001c0007002cc000b00034001f0004400070001c0035000d400e90003400070001c00070004c000d00544000d0012400070001c0011001b4000b000ac00070001c0065000340a850003400530001c00070002c01010003400610004400070001c000d0005c001d00094000b000a4000700164000d000f400000004c00070001c00110002c0000000a4000d000d400070013c00b528d440017000ac000b0001c0007002240013000440011000ec00070001c00d30002c008b00034011b0001c00bf0018400d30010c00290005c00070004c0049000bc000d0012400070001c000700034035b0002c001d002d40007) (extra := [80809, 80989])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row80809
    · exact row80989
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row83269 : Good 83269 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row86239 : Good 86239 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row86719 : Good 86719 :=
  row_sound (cs := [[61], [61], [337], [61], [15401, 3], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row86869 : Good 86869 :=
  row_sound (cs := [[281], [281], [29], [281], [89], [29]]) (by decide) (by decide +kernel)

theorem blk19_2775 : Span 19 2775 2903 := by
  apply block (n := 128) (bits := 0x7c00df002b400070001c00250010c000000094002f0001c000d00000009d0004c06110001c00070001c000d00044000b0016400070001c00830034c004900000000d0001c00070002c0013000a4000d0013c000d0001c000700274012500034000b002fc0007000ac002b00094003b0003400070001c00350002c000d0005c00ad000f40007001ac00a30007c000d004f4000b0001c00610045400f10004400110001c00070001c00290002c00670019400170001c00070009400c70003400890001c000700044000d0004c000d00184001f0001c00070007400490002c00f10014c000700034002f001c40011000d400070001c000b0031c0059000f4001f004340007000a400c10022c00250002c00070001c00070007c0017000f40000) (extra := [83269, 86239, 86719, 86869])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row83269
    · exact row86239
    · exact row86719
    · exact row86869
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row88129 : Good 88129 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row89449 : Good 89449 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk19_2903 : Span 19 2903 3031 := by
  apply block (n := 128) (bits := 0x5c0061000ac003d0007400070002c000d00584000d000f4009d0001c000700034001f00904000b0001c0007002d4001d0003400170007c00250001c00fb0002c00110003400430001c00070001c000d0010c000d00274000b0001c0007000f4002f000ac002b0004400070003400000002c00470030400070001c0007003a4003d00404003b0001c0007000740011000f400250004c00430001c001700ea4003d0002c006100034000700224001f0046c004900044006b0001c000b001b400130007c000d000ac0007000bc001d0005c00000002c00070001c00110018400250003400b30019c00070004c000b03ed4008b0003400070001c000712e14000d0004400170002c0007000ec00710007400290011c00130001c003d00034000b) (extra := [88129, 89449])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row88129
    · exact row89449
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row93979 : Good 93979 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_3031 : Span 19 3031 3159 := by
  apply block (n := 128) (bits := 0x1c002b0002c00290004400250043c00070007c003d000ec005900034000b0001c00070007401330003400830003400070001c00130002c000d0000000070001c0007000bc006500184000d0001c00070005c004700044001f00e2c00070001c0097000a4001d0002c01150001c0007002cc000d0159400950003400110001c000b0029c000d001b400130001c00070041c00c10025c00890002c003b0001c00d300034001100074004f0001c00070001c000b0004c007f0005c00070001c000d000ac002b000ac00110002c000700314000d00094004f0022c00350001c001300164000b001ac001d0001c00070004400530011c00bf07504000d0001c0007003c4001d0009400e50004c00070001c001f0022c000b0003400070001c0067) (extra := [93979])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row93979
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row95239 : Good 95239 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row97579 : Good 97579 :=
  row_sound (cs := [[61], [61], [61], [61], [61], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row98419 : Good 98419 :=
  row_sound (cs := [[61], [61], [109], [61], [109], [61]]) (by decide) (by decide +kernel)

theorem blk19_3159 : Span 19 3159 3287 := by
  apply block (n := 128) (bits := 0xac00f10001c0017004e4000d00000000d000a400070001c001d0007c001100044003d0001c002f0003400a70002c01390009400070001c00250005c016f0007400070001c000b003ec04e1000000175001c400070001c000d002b402f90002c001f0001c004f002fc0011014a400170016400070001c000b0007c00430004c000d0001c00250054400290003400610002c0007000d4014b0037c00530003400070001c00e50007c000b000f408a50001c00070001c0011001fc000d00574008b0001c0007000341a7d000a4000d003bc00070004c001700034000b0004400070001c0007000a4009500034001f0001c00070002c000d00274002f0000000130001c001100124000d0005c000b0001c000700034006b0013c001f012c40007) (extra := [95239, 97579, 98419])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row95239
    · exact row97579
    · exact row98419
  · decide +kernel

theorem blk19_3287 : Span 19 3287 3415 := by
  apply block (n := 128) (bits := 0x164000d00094000d0001c000b0004403010003400470001c00070001c0013000f4004f0002c00070001c00070025c003d0004400110001c000700454000b000f4000d000ec00530001c00070003400350007c006b0002c000700074002b00034002b0003400070001c001f0022c000b003040013004640007000a4000d0004401070007c00070001c00070005c000d007cc013d0001c000700034001d0004c000b0004400110001c00070009400490007c00250011c00070002c007f0028c00170003400070001c001300044001100034000b0003400070001c007f00074000d0022c00070001c00070002c000d00044000d0004c00070001c03370003400250014c000b0001c000700034006100034050b0001c000700044000d0002c0013) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row102859 : Good 102859 :=
  row_sound (cs := [[101], [101], [337], [101], [47389, 5], [101]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row103699 : Good 103699 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row104089 : Good 104089 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row106219 : Good 106219 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_3415 : Span 19 3415 3543 := by
  apply block (n := 128) (bits := 0x1c000b000000061000d400070001c00490004c00e30020c00650002c0007000340011003c40139000a400250001c000700034000b0046c009d0001c00070018400170019c00110003400d30001c000700b7400fb000bc00590003400070001c00430013c000b0004c00070001c00a33f6a4001f0005c000d0001c00070002c0035001ac00290082c00950001c008b0013c001100034000b0001c00070001c000d0027400000003400170001c00070002c000d00124001d0004400070004c002f00000000d000f4000b0001c0007000340025004cc01250001c00070005c00110002c00df003a400130001c000d3190401b70029c00ef00074000700194001f0000001cf0004400070001c010f0003400170002c00ad0001c00070001c002b) (extra := [102859, 103699, 104089, 106219])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row102859
    · exact row103699
    · exact row104089
    · exact row106219
  · decide +kernel

theorem blk19_3543 : Span 19 3543 3671 := by
  apply block (n := 128) (bits := 0x1c00070001c0013004f401150004400830001c00070172c00290003400c50028c00070001c000d00074000b0003400670001c00110007c000d000d401190001c00070002c00890004c003d0013c001d0001c004300034002500044000b0005c00070001c06c500034018d002fc00070001c000d0002c01b70013c001f0001c00070001c00610004c02ef00124000b0001c00170007c92b90010c00a7001b40007000bc00250002c010d00094000d0001c0013000d400710031c002b0001c00070007c003d0005c48590003400110001c001d000f4000d0002c001f0004c00070001c003d0025c000d0010c00290001c000b00044003b0009400170001c00070001c7fb50003400130002c002f0001c00530007400470019c0011000ac0007) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row110629 : Good 110629 :=
  row_sound (cs := [[1621], [1621], [113], [101], [397], [113]]) (by decide) (by decide +kernel)

theorem blk19_3671 : Span 19 3671 3799 := by
  apply block (n := 128) (bits := 0x14c003b0001c00070002c000d0007405990007c00170001c00c7000bc015100044000b0009400070007400950f3c4009d00224000d0001c00070002c00e90007c020b0029c00070004400ad00964001d00034000b0001c002b000ac008b003ec01330012400070019c001d0002c000d0009400070001c002500034001300094000d004940007000ec064900034004f002d400650001c00070009400290002c00890001c00070004c000d0007401370005c00970001c000b000ac00110004402c5001fc000700034006d0007c018d0002c00130001c0007001c400a30010c000d0004400070001c000b0043c001d000bc00070001c0047000a400000004cba410002c00070001c001100044003b00124001f0001c00070005c000b003bc000d) (extra := [110629])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row110629
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row114229 : Good 114229 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row115879 : Good 115879 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk19_3799 : Span 19 3799 3927 := by
  apply block (n := 128) (bits := 0x2c001d00464000d0001c00070001c001100034079d00034000b0001c0089001ac00ef0003400350001c0007003a4000d0002c00490004400430001c000731994000d0007400130007c000700034013900094002b000ac00df0001c00110003401070002c0017000bc00070001c00610004c5dfd00034004f0001c000b0025c001100044001d00034000700434001f00000000d0002c00590001c001300094006700314000d000a400070052c000b000340097000ac002b0001c0007010b4041b00034007f0002c00070001c001700044002f0007c00470001c000700304000b00074007f002cc00070001c001f000f40013001b400110001c00710003400bf0005c00290001c00070001c000000034000b0027400350001c000d000440685) (extra := [114229, 115879])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row114229
    · exact row115879
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row118819 : Good 118819 :=
  row_sound (cs := [[97], [73], [73], [97], [73], [97]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row120709 : Good 120709 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_3927 : Span 19 3927 4055 := by
  apply block (n := 128) (bits := 0x1c00070249400c500224001f0003400070012400290011c000d0005c001d0001c00070004400590002c000d0001c0007004dc004f00034001f0004c00070001c000b0018400000003400110001c00070007c002b000a400350002c015b0001c0007000f4000d003c400fb0001c000700044000b00194000d0040400610001c000700034065b0043c006d0002c00070004c00250003400110031c00070001c000d0028c000b001fc01250001c00070001c0029000ac00170013c00130001c00070010c0025001fc010f0014c0007000d4009d00000000b0019c000d0001c00070007400110004c023b0005c00070002c04cf00034001f0003400c10001c000700454000d002b4000b000440007000a40013000ac000d0009400070001c0017) (extra := [118819, 120709])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row118819
    · exact row120709
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row123049 : Good 123049 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_4055 : Span 19 4055 4183 := by
  apply block (n := 128) (bits := 0x2cc014b0001c000b00034013d00c0400110004400070025c00490003400430002c00070001c000d0019c000d000bc00130001c00070001c000b000440025001c401610001c003b003bc00250022c000d0002c00070001c03ad0004c025f00044000d0001c006500304000b0005c010d0001c00070014c00e500074002900034003d0001c0011005440035000d400490027400070001c0025016b4000b0009400170001c000700034007f00044000d0004c00070002c000000034001d000a400070001c000701304007f000ec000b0001c00070005c000d000a400130046c00070001c00070002c000d0009400950001c00070003401c900044003d00074000b0001c00070004c0017000f4000d004cc0007000ac002b0002c00290020c0011) (extra := [123049])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row123049
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row127609 : Good 127609 :=
  row_sound (cs := [[56101, 28051, 7013, 3], [56101, 28051, 7013, 3], [113], [101], [89], [113]]) (by decide) (by decide +kernel)

theorem blk19_4183 : Span 19 4183 4311 := by
  apply block (n := 128) (bits := 0x4400110003400070001c000700164002900074003d0002c00070001c001f0014c000d0004c00110001c000700184000b0013c000d0001c0007002b400e5000340035000d400070001c00b500044001300034001d0005c00070001c000d0013c000b0007c00490001c0025000a4000d000940011003ec00070002c001f001b400000117400070001c001700314003d0007c000b00074000700044000d000f400df0019400130001c001f0002c006b000ac002b0003400070001c00350005c00110007c000b0001c0029001fc01150004c000d0001c00070038c00530002c006d000ec002f0001c0007001fc01190003400170001c00070001c00130019c0b8d0003400bf0001c006100124000d0002c00250001c00070007400c70007c000d) (extra := [127609])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row127609
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row132019 : Good 132019 :=
  row_sound (cs := [[1009], [73], [29], [101], [73], [29]]) (by decide) (by decide +kernel)

theorem blk19_4311 : Span 19 4311 4439 := by
  apply block (n := 128) (bits := 0x3400430029c001d0058400170001c0007000f40011000440013000a400070001c003d00b14000b0003400070001c00070109c00e50009401990003400070002c01070004c000d0010c00070001c000700434001f00000000b0001c00070001c00110003400590031400070001c00130002c00170003400290031c00070001c000d001c4005300044000b0001c009500094000d003a400250004c00070001c011b0002c000d0005c006d0001c001100034001f0039400c70001c00070001c00d3000340013000bc00070001c000d0025c00d30002c01370001c0007001ac00650012400250019c00070001c000b0004c001d01a8c00c10007c00070049401010022400970002c000d0001c00070005c001f00034003d0001c00070001c000b) (extra := [132019])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row132019
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row133279 : Good 133279 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row133519 : Good 133519 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_4439 : Span 19 4439 4567 := by
  apply block (n := 128) (bits := 0x1c00070002c001d0009400290004c00250001c00490037c000d001ac000b000f400070001c002900044000d00074001f0001c00070002c0013002ccf281000bc00070001c004300074002b000ac000b0001c000d0082c000d3475400170025400070004c000d0002c00250003401390001c00070004401150052c000d0001c0007000a4010f00584001d0010c000d0001c0007004e401510002c00110045400070001c0071000d4002f00034016f0001c000b0046400250004c001f0016400070004400170022c000d0002c00070001c0067001b400a30011c000d0001c00070001c000b0003400110014c00890001c0151002d400ad0005c00290002c00070007c000d00000008300094001d0001c00c5000bc000b0000000e3001940007) (extra := [133279, 133519])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row133279
    · exact row133519
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row137659 : Good 137659 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row140269 : Good 140269 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk19_4567 : Span 19 4567 4695 := by
  apply block (n := 128) (bits := 0x66400130001c0007001b4001f3e194000d0005c000b0001c0047000ec003d00034001d001840007004cc00000002c009500034010d0001c001f0038c0011007cc01910001c0007000ac006b00164000d0007c00070001c0013004dc00610002c00350004400070001c006d0003400670003400070001c000b0005c00b50007c01750004c00070028c000d000bc00290002c00070001c0007004cc0097001b4003b0001c000700034000b0007c00130004400070001c003d0011c01990019c000d0002c0007001c400e90013c00a700034007f0001c00110004c000b00094009500034000700074008b000a4009d0000000e50001c002f0013c00c700044000d0020c00070001c00bf0007c000b0054400070001c001700034006d0003403c7) (extra := [137659, 140269])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row137659
    · exact row140269
  · decide +kernel

theorem blk19_4695 : Span 19 4695 4823 := by
  apply block (n := 128) (bits := 0x254004f00044001100094000700394000d00634001f0052c00070001c00070010c00130002c04b10001c0007000340017000ec006d0059c00a30001c000b0014c001f000ac002b0001c00070004c000d0004404bd0002c00070001c0025010b400df0005c00650003400070001c000b0010c01010029c00110001c011900074023b082c4000d0002c0007003ec0025000340035001b400170001c000700044000b000340059000ac000700274000d0009400650013c003b0001c0007003c4000d0010c00110001c00070005c00130022c000b001fc00070001c00070003404d50013c00130001c00070002c00110003400c1001fc00290001c000d00094001700074000b0001c0007000d400490004400110007c00070001c00070002c00c5) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row146719 : Good 146719 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row147319 : Good 147319 :=
  row_sound (cs := [[44491, 7], [37], [37], [101], [37], [701]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row148249 : Good 148249 :=
  row_sound (cs := [[50581, 7], [181], [701], [401], [661], [421]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row148399 : Good 148399 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk19_4823 : Span 19 4823 4951 := by
  apply block (n := 128) (bits := 0x1c000b0007c015d00000000d0001c00070001c00000004c00110002c00a70001c0107004f4011b0003401610001c00070001c000b00094003d0003400070001c0013000ac000d000a4001f0002c0007000bc2a8900494001d0000000070001c000700034000b0025c009d0004c00070013c0265002cc015d0011c00e30001c000d0009400e500000017f0004400070007c006701b64000b0007400070001c0007000ac0029000ac006b0001c00070002c00110005c008b40174000d0001c00070004c003500034000b0001c00070001c003d005bc001f00034001d0001c00070002c0049000a400170001c000700194014b0020c000d00094000b0001c0011000a4001f000ac000d001c40007004e40c890002c033d0004c00470001c0007) (extra := [146719, 147319, 148249, 148399])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row146719
    · exact row147319
    · exact row148249
    · exact row148399
  · decide +kernel

theorem blk19_4951 : Span 19 4951 5079 := by
  apply block (n := 128) (bits := 0x25c00170001c000d0009400130007c00e90002c000700124000d0018400490003400070001c000700274000b00044000d0007400070004c00290007c020b00454000d0001c00070019400e50003400530001c00070009405290011c000b0003400130001c00070bdd400170007c00290040400070002c000d00044000d000d400070001c000700034006d0004c000b0001c00070001c00fb0003400890005c00110001c00070002c00250037c00b5000a4000700074000d001fc004900184000b0001c000700044000d0019c01c90034c00070003401330002c00c700904001f0001c003b002b434c9001b40011003c400070001c001d0007c00470009401370001c002b0005c002f0002c00130003400070004400110019c000d000740007) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row155119 : Good 155119 :=
  row_sound (cs := [[97], [37], [29], [97], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row155599 : Good 155599 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_5079 : Span 19 5079 5207 := by
  apply block (n := 128) (bits := 0x4c000d0117400070001c001d0003401850041c00d30007c00070004406df00034000b0027400070001c001300000001f000340445002d400070002c000d000ac00110007c00070001c000700074007100000000b0004c000700034001f000a40061000f400070001c00070002c016702ee4003d000ec00070001c0025002fc001300034000b0001c000700124001100a8400490003400070001c004f0002c002b0007c01510001c00070004c05d1000d4000d0004400070001c00170038c00130025400070001c0007005d400710002c00650001c00070001c0011000f40043003bc00590001c000b000bc000d0005c000d0001c00070001c003b000f4000d0002c00670001c006b00034009d00034001d0001c0007000a4000b00034003d) (extra := [155119, 155599])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row155119
    · exact row155599
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row156979 : Good 156979 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

theorem blk19_5207 : Span 19 5207 5335 := by
  apply block (n := 128) (bits := 0x2c002500184003b0004401190001c01151b0140115002d4000b0003400070004c00df005ec001d000a400070001c00110002c000d00454000d0010c00070001c001d003a4006b00094000b0001c002500034006700034004f0030400070014c000d0002c001f0007400290001c01010005c000d0004c000d0001c00070001c003d004dc000d0039400070001c00a70003400950002c00ad0001c0007000ac001300044001700184001d0001c000b002cc000d23a34018d0001c00070001c000d00194001f0002c00110001c002f0079c0043004cc000d0005c0007001fc000b000d400c500000000d0001c009700044001f0003400130002c00070001c002b000ac029500034009d0001c001700124000b0058400110001c00070001c001f) (extra := [156979])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row156979
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row161059 : Good 161059 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_5335 : Span 19 5335 5463 := by
  apply block (n := 128) (bits := 0x7400070001c0d210014c000d004e4000b0001c00130003400290019400110037c0007000d400170002c00130010c00070001c000d0029c002b000ac00b30004c000700044002f0031400610039400070001c008b0007c03f10002c000d002240007002540ed50034c00110124c000d0001c000b0009400c10034c0025000f400070007400970007c015b0002c00170001c00710004c000d000ac002b0001c0007000ec000b00094000d6a54400070001c01750007c00110025c00c70002c00070005c001d0003400250016400070001c002900000000b0020c00110004400070001c000d00124000d0004c00610001c00070013c0017000f4001f000ac000700034001100074000b001b400070001c00bf000d40013000f4002f000940007) (extra := [161059])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row161059
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row165229 : Good 165229 :=
  row_sound (cs := [[241], [37], [37], [101], [37], [241]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row167269 : Good 167269 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_5463 : Span 19 5463 5591 := by
  apply block (n := 128) (bits := 0x5bc003d0061400070004c0011003bc00170003400070001c004900074000d0002c0000000a40007000bc000d01664000d0004400130001c000b0022c0059001b4000d0005c00070009400890003400250002c00070001c001100164001d0004c01330001c0007002d4000b0040400530010c00070001c00170052c00470004400290002c0007000340013000f400490007c002f0001c0007000ac000b00074006d0001c00070059c000d0005c00fb0003400070001c0043000ec00000007c014b0003400070001c001100044000b0049400830001c00ad0028c000d000a4000d001fc00070002c00c10003400490009400110001c0007000ac002b00034000b0001c00070001c000d0004c01a50054400070001c003d0002c000d0011c000d) (extra := [165229, 167269])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row165229
    · exact row167269
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row170299 : Good 170299 :=
  row_sound (cs := [[109], [109], [29], [109], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row170899 : Good 170899 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

theorem blk19_5591 : Span 19 5591 5719 := by
  apply block (n := 128) (bits := 0xf4000d00254009d0001c00070003400350010c00670002c00530001c000700044008b003c4000d0004c00070005c000b0000000f10007400070001c00070013c003d0027400110002c00070001c006d0025c00130030400070001c004700000000b0010c000d0001c0007000440025002b410f1000bc001d0001c00070004c001f000340097000d40007000a4017f01204000b0005c002b0001c000700184000d00ca4015d0001c00070002c001f0019c00590025400070001c0007000341d7d00094000b0007c00070020c00c5000ec03d10004c00710001c000d0002c001100044007f0001c0007002cc000d0028c004f00464000b0001c001d0005c001300454000d00044000700644001f0002c0133000f4000d0001c000700094010f) (extra := [170299, 170899])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row170299
    · exact row170899
  · decide +kernel

theorem blk19_5719 : Span 19 5719 5847 := by
  apply block (n := 128) (bits := 0x1c009d0010c00130003400ad0002c0007001ac000d0005c02dd0003400130001c00890034c000b0013c001f0001c0007003140011000ac000d000a400470001c00250003402a10004c00170019c0007000740b1100034000b0004400070001c000d0009400490037c01010012400070002c001300b7400b30003401250001c0011000340065004e4000b0001c00070046c001d0009400290019c000d0001c00a30002c0011000440011003a400070001c001700034001f00034000b0001c0007000bc0083001fc0013005d400070007c00650002c000d0031c00070001c010d0003400610005c00250001c00070001c019900034002b001c400070001c000700394006b0002c008b0016400070001c000d0041c001d0012400110001c000b) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row177019 : Good 177019 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_5847 : Span 19 5847 5975 := by
  apply block (n := 128) (bits := 0x5c00070001c001f0003404bd00224000d0004c00070001c06c5001c4000b0007c000d0001c016f0014c001d00034002b000ac00070002c0067000bc001300034006b0001c002900044000d0007c000b0028c0007003c4000d02fd4000d001b400070001c00070002c004f0007400110001c00070001c003b00034005900584000b0001c0067002fc00250003400430001c000700044000d0002c0017004cc00070001c002f00000000d004dc001d0001c00070003400a30069400110004c006d0001c000700034013d0002c000d0005c00070001c02b30007c006d0003401670001c000b002740013000d40025000340007000ac009500454000d0002c00290001c00170007c00110025c000d0009400070004c000b0003400710013c001f) (extra := [177019])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row177019
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row180949 : Good 180949 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row181219 : Good 181219 :=
  row_sound (cs := [[5801, 3], [2341, 1171], [29], [5801, 3], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row181399 : Good 181399 :=
  row_sound (cs := [[13921, 6961, 59], [73], [73], [101], [73], [421]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row182179 : Good 182179 :=
  row_sound (cs := [[61], [61], [181], [61], [181], [61]]) (by decide) (by decide +kernel)

theorem blk19_5975 : Span 19 5975 6103 := by
  apply block (n := 128) (bits := 0x3400a30007400130001c000700044001100034000b0001c000700124000d0007400b5005bc004f0001c00070002c002b0004c002500044000700034007100034002500000000b0001c00070003406f10005c011b0007c0007003bc00110002c001d0003400070001c000700074001f001ac02b30003400070001c018d0000000430004400170001c00d30000000250002c000d0018400070001c001f0011c00000038c00350001c000b0013c00290003400130001c00070005c01a30019c00490002c00fb0001c001d001fc000d00044003d0001c00070013c000b0004c00e90007c01910001c0007000340017000ac002b0002c00070001c001f0003400650030401070001c000d00074000b0007c008b000ec00070010c018500044009d) (extra := [180949, 181219, 181399, 182179])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row180949
    · exact row181219
    · exact row181399
    · exact row182179
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row183439 : Good 183439 :=
  row_sound (cs := [[41], [41], [29], [41], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row186019 : Good 186019 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row186379 : Good 186379 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row186799 : Good 186799 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_6103 : Span 19 6103 6231 := by
  apply block (n := 128) (bits := 0xa400b50133c001700000000b0001c0007241b4002500d64000d0031400070007400430002c00130000001330001c01370007c00f10003400530005c0007004f4000d00000003d0003400110001c00070004c000d0002c000d0039400070007c001d00274000d00094002f0001c000b00034004300db400f10001c00070011c0059004645cbd0002c00070001c000d000ac00130013c00110001c000700694000b0005c001f0004c00070001c00070020c00b300094000d0002c000700044003d00544004300124000d0001c0007000f4000b000bc00170001c00070001c003d0003400110003400070001c007f000ac000d0014c00670022c00070004c00df00094000b0000000250001c0007000343ee10018400290029c00070002c0047) (extra := [183439, 186019, 186379, 186799])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row183439
    · exact row186019
    · exact row186379
    · exact row186799
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row188359 : Good 188359 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row189139 : Good 189139 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row190369 : Good 190369 :=
  row_sound (cs := [[], [109], [109], [], [109], [281]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row190669 : Good 190669 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_6231 : Span 19 6231 6359 := by
  apply block (n := 128) (bits := 0x1c00070001c00000003400290018400590001c000d0046c00350002c00000001c00070005c000d0037c002b0009400070001c000b000ec001100074000d002cc00070001c001305e54006d0002c000d0001c003d00074001700034060d0004400070001c000b0007c1a2d0003400490001c000700124000d00000001d0002c00070001c001100094000d0005c00070001c015d00034000b023e400130014c00070025c010d00034008300044001f0001c000700000002f00034003b0007400070001c000d0004c000b002d400070001c00110028c000d001640025000f400070002c00e3000340061000ac002b0001c00130005c01b100044000b0010c00070001c004f0022400350003400070001c00070002c01750059c0049000340007) (extra := [188359, 189139, 190369, 190669])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row188359
    · exact row189139
    · exact row190369
    · exact row190669
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row191929 : Good 191929 :=
  row_sound (cs := [[41], [41], [73], [41], [73], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row193789 : Good 193789 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_6359 : Span 19 6359 6487 := by
  apply block (n := 128) (bits := 0x4400110038c00070001c01510005c000d0002c001d0001c000700034009d0028c000d0001c0007000ac000b00034002f0019c00d30001c00950004c00000011c00170002c00070014c000d00044000d006bc00b50001c004300094000b00634003d0056c000700034021d0068c00970007c00110001c000700034001d0019c000d0001c00070001c002b00184000b0004c017f0001c001d00044011b0007c00c50003400070002c0017002d40025012a400070001c001f0043c001300644000b000d400070022c0000000340139000a4003b0001c00070002c003d0003400470001c000700044000d000ac002b0010c000b0001c0125016b4000d0007c006b0009400070001c00250002c00110061400130001c000700034001d002b40065) (extra := [191929, 193789])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row191929
    · exact row193789
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row194869 : Good 194869 :=
  row_sound (cs := [[61], [61], [29], [61], [109], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row196549 : Good 196549 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row196699 : Good 196699 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

theorem blk19_6487 : Span 19 6487 6615 := by
  apply block (n := 128) (bits := 0x3402ef0004c001f0002c00070001c00a7000bc00110003400070001c00490011c000b000ac002b00034000700094001300574001f0028c00070001c006b001b40493001c4000d0001c00070001c004f00034000b0007400070001c00c70005c001100034025f0001c00070002c003d0007400df0003400650001c002f000a4000d00000000b0004400070001c00000010c001718f6400070001c00830002c006d0109c01bb003bc00070001c00110004c001d4a584000b0001c000d00304001f0012400710005c00070001c000d0002c006100044013d0001c00130022404630010c0107000bc00070001c00b3006dc02c500074000d0001c0011005d403c70002c00670004c00070001c000000394009d0003400070001c000b002d400bf) (extra := [194869, 196549, 196699])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row194869
    · exact row196549
    · exact row196699
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row198769 : Good 198769 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row199819 : Good 199819 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row201919 : Good 201919 :=
  row_sound (cs := [[421], [181], [29], [421], [2333, 3], [29]]) (by decide) (by decide +kernel)

theorem blk19_6615 : Span 19 6615 6743 := by
  apply block (n := 128) (bits := 0x1c001100184000d00074004f0001c00070046400176d454000b0000000070001c000700034002b0004400c1000a400070002c0595000d4004f0025c001f0001c000d0045400e30005c000b004e40007002b400250007c0053003a400070001c00070002c004f0073c000d001ac00070001c016f00044000d0004c000b0001c00070007c002b006c40029000740007002fc00490002c010f0003400110001c00470049400130009400c10001c00070005c000d00194000d0000000f10001c00070004400110002c001f001b400070004c044500034007f0043c00c10001c000b005740017000a400110013c00070019c000d00094007f0002c00130001c003b00094000d000f4000000584000700034000b0014c003d0005c00070001c0007) (extra := [198769, 199819, 201919])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row198769
    · exact row199819
    · exact row201919
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row203449 : Good 203449 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_6743 : Span 19 6743 6871 := by
  apply block (n := 128) (bits := 0x7c000d0001c00b3001c4003b00194000b0001c00070004400130003401a300034002b0001c00250002c000d0007c00430005c00070001c002900044000d0019c000b0001c001f003040061004f4000d005ec00070001c01370002c014b0007c01010001c0017000d4010d00034001300124000700544000d00094008b0027400470001c00b50118c00110002c0083000ec00070003401910004c006b003a400070001c000b00075cce5000bc000d00044000700224015b0007c009d0002c00070001c00130010c00000003400170003400070041c000b0029c000d0031c00350001c002b003ec001d0007c000d0002c00070001c006d001fc00950004400070001c01850187c000b0003400430001c0007000f4002f0007c0013000340007) (extra := [203449])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row203449
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row208519 : Good 208519 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row209719 : Good 209719 :=
  row_sound (cs := [[1021], [1021], [3109, 5], [401], [397], [421]]) (by decide) (by decide +kernel)

theorem blk19_6871 : Span 19 6871 6999 := by
  apply block (n := 128) (bits := 0x94000d00044000b0001c00070004c015d0000001150001c000700034002b0002c0035000bc00070001c001100034016100224010f0016400070001c00c7000740049000a400070001c00650009400170002c01c90003400070001c57c5000a400470004c00070001c000b00000026b0106c000d0043c000700274001f00034001d0002c00070001c0007001b400130003401510007c0007000d4000b0004400250003400070001c0007001c4000d01544017b0002c00070004c00df0046c000d0007400110001c006100034000b0003400250001c00070001c001f003c401c1000ac00130001c000d000440049000f404e1000940007000bc007f000a4000b0011c001d0001c01af0010c00ad0004c00110001c00070002c007f001240017) (extra := [208519, 209719])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row208519
    · exact row209719
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row210739 : Good 210739 :=
  row_sound (cs := [[99901, 11], [37], [37], [101], [37], [97441, 83]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row212209 : Good 212209 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row213079 : Good 213079 :=
  row_sound (cs := [[41], [41], [349], [41], [349], [41]]) (by decide) (by decide +kernel)

theorem blk19_6999 : Span 19 6999 7127 := by
  apply block (n := 128) (bits := 0x1c00130005c002f001ac00070001c00070007c00430002c0011000f4000700094000d066d400250029c00070001c000b0034c000d0000000170001c00070004400470034c000d0002c008b0001c0029000340035001b4001300074000700404000b0003400110004400a30001c000d000bc00250027400000002c0007000ac00830004c001f0019400070001c005900034000b002fc000d005bc00070007c001733184003d002b4000d0001c00130019c0011002cc001f0001c0007000ec009700544000b0003400070001c00530028c004f0005c00c10004400070002c002b0011c000d0000000070001c01390003400fb003bc000b0001c0007001fc001100034001300b1400170001c00070002c001f0003405990069400070001c000d) (extra := [210739, 212209, 213079])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row210739
    · exact row212209
    · exact row213079
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row214759 : Good 214759 :=
  row_sound (cs := [[117841, 58921, 17], [181], [29], [601], [181], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row215179 : Good 215179 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row216649 : Good 216649 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row216829 : Good 216829 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row216919 : Good 216919 :=
  row_sound (cs := [[397], [397], [397], [101], [397], [397]]) (by decide) (by decide +kernel)

theorem blk19_7127 : Span 19 7127 7255 := by
  apply block (n := 128) (bits := 0x19c00070001c00110013c01150002c00070001c000700034002b0007c00590001c000700634000b000f4000d00044000d0001c001d00000006b0003400000002c00070030400250007c000000034003b0001c00110005c000b000a4017b0001c00070001c000d00094000d0025400710001c00c500074001300044002b0001c00070001c003500034000b0025c004f0001c000700124017f0009400490010c00070002c000d0007c000d29e5400070001c003d00734001d00000000b0005c00070003400650004400e30009400130001c00070002c01cf00000002b000ac00070001c013d00164006700034000b0001c00170009401cf0004c00c70003400070001c00590002c000d0056c00070001c000700044006d03eb4000d0001c0007) (extra := [214759, 215179, 216649, 216829, 216919])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row214759
    · exact row215179
    · exact row216649
    · exact row216829
    · exact row216919
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row218149 : Good 218149 :=
  row_sound (cs := [[349], [73], [29], [101], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row219649 : Good 219649 :=
  row_sound (cs := [[62861, 3], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

theorem blk19_7255 : Span 19 7255 7383 := by
  apply block (n := 128) (bits := 0x3c400470002c0007000a400170003401990009400070001c002500044000b0003400530007c00070001c000d00fd4010d0073400070001c00670009400950005c00110001c000700034004f00704000b0007c00070001c00970003401010057400c10022400070002c001f0004de7790003400170001c0007000ac002b0037c000b0003400070001c00000025c00110007400070001c00130002c000d006bc000d0011c00070005c00d3001b413d50007c000b0001c00350009400d30003400250004c00070001c000d0002c17c900034001d0001c0007000ac000d0014c01150001c00070001c0049000ec00130068c00a70001c001f0003400000002c01d3000440007004549815000bc00250005c00070001c000b0004c00ef004940029) (extra := [218149, 219649])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row218149
    · exact row219649
  · decide +kernel

theorem blk19_7383 : Span 19 7383 7511 := by
  apply block (n := 128) (bits := 0x22c001d00164004f0003400070025406fd000f4000b000ac002f0001c0007003bc00c10025c000d0005c00070002c00110043c003d0004c00070001c015b00094006d00034000b0001c00070001c008900124003d0004400070001c00170002c000d00184000d0001c00070020c0035000a4001f000ac000b0001c0011000340137000bc001d0014c00070004c65c50002c0025039d4006b0001c000d0018401330004400110001c000700074000d0016400710082c00130001c01bb000f4016f0002c00170001c00070001c00290072400c10010c000d0001c000b000f400250004c007f0009400070001c001d0004400110002c00e90001c0007002b4001f000ec007f0018400070038c000b00574000d0027400110001c0043000340049) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row225859 : Good 225859 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row226549 : Good 226549 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_7511 : Span 19 7511 7639 := by
  apply block (n := 128) (bits := 0x1c001d00034018d003a4000b000ec00070005c002b0003400250012400110001c000d0002c01750012400130001c00070014c000d0007c006100224000b0001c00a70004400170013c01910001c0007000f400710002c009d00404000d0001c00070011c0025005ec00110001c000700184002b000ac002b00034001f0001c0013015dc001d0002c01190001c000700044003b00274000d005fc00070001c000b000d401070039400670004c00070001c00250003400110002c00070001c00070007c0000000740125006c40007000bc000b001c40013000a4003d0001c00070005c000d001fc00b50002c00070003407090003400670000000070001c00070004c000b001fc001d0001c00070034c0097000940017000ec00350001c0007) (extra := [225859, 226549])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row225859
    · exact row226549
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row231169 : Good 231169 :=
  row_sound (cs := [[61], [61], [29], [61], [61], [29]]) (by decide) (by decide +kernel)

theorem blk19_7639 : Span 19 7639 7767 := by
  apply block (n := 128) (bits := 0x34000b0001c011b002cc001100fc4010f000ac00070001c00b50002c000d0004c00070001c0089000340029004cc0017000440007001b4002500034015d0007c00070001c00ef000bc00130002c00a30001c00070001c000d011a400350007400070001c000b0010c000d0007c003d002d4000700034035b0003400110002c00070001c001f000a4000000094000d0001c00070001c000b010fc01190012400130001c001100044003b00034015d0002c00070016400610010c01610009400070001c00070037c000b00044000d0001c0007000ac002b0059c30290025c00250001c002900094003d0003400890001c00070001c00130007c000b0003400170001c00070145c000d0004c01390001c00070002c001100044000d000bc0007) (extra := [231169])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row231169
  · decide +kernel

theorem blk19_7767 : Span 19 7767 7895 := by
  apply block (n := 128) (bits := 0x28c001f0009400070001c002500034002b0002c0013000d400070001c00c10004400610011c00070001c000b00194001f0019c006b000340007000ec00e90004c00530002c00110001c00070005c009d00464000d0001c00070010c000b00094006d0039400070001c001300044002b00034002b0002c00070007401df0019c00170003400070001c00070046c000b0056c00110004c00070001c01b7002fc004f0052c01cd0001c00070003400290003400250005c000700044001d00034000b001b400470001c000d43ed400c100254002b0007c00070002c01c10025c00110031400e50001c00170004c001f000a4000b0001c000700664025f00074002f0007c000d0001c00070002c0059000340065003ec0007001c4001f0005c00c7) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row236869 : Good 236869 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row237859 : Good 237859 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_7895 : Span 19 7895 8023 := by
  apply block (n := 128) (bits := 0x39400170011c00430002c001f0001c00bf00074000d0028c000d0001c00070001c000b00644000d0694400070001c00070003400110005c001f0002c0007005d400290003400c5000d400070001c000d0007c000b0195400110004400070004c000d001ac011b0018400170001c002b000ac017b0004c002f000f400070031c001100994000b1aa44000d0001c0007087d4004300074001f0001c00070002c00950003400470003400970001c00070007c00a70004c000b0034c00070001c0035002d4000d00d6400070001c00110002c001700000001d0009400070007c001300034004300034000b0001c00ad006dc004900044001f0001c00070001c000d0002c003d0005c01e70001c007f0013c00df000f4010d000740007000340000) (extra := [236869, 237859])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row236869
    · exact row237859
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row240769 : Good 240769 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

theorem blk19_8023 : Span 19 8023 8151 := by
  apply block (n := 128) (bits := 0x2c0007000940067000ac002b000ac000d0001c001f01384000b0003400490005c00070012401e70004c00590003400070001c000700094000d0037c021d0010c0007002cc004f00044000b000a400070001c00130040400250007c00710001c00070002c00f100034002b000ac00110001c00070025c0115000d4000b0004c00070001c000d0005c000d0057400070001c006b0002c000d00124006d0001c000700034002500194001300094000b0001c01cf00034006d0007c00110022c00070001c002f0002c00490013c002b0001c00a30004c00430003401330003400070004407570007c000d0046c003b0001c001d00164000d0002c000d0057400070058400ad000a400110063400530001c000b0007c04810003400000001c0007) (extra := [240769])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row240769
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row245899 : Good 245899 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

theorem blk19_8151 : Span 19 8151 8279 := by
  apply block (n := 128) (bits := 0x19400a70001c00070005c000d0025c000b001fc00070001c0061000f40013006dc00ad0001c00070002c00250003403fd0010c00350001c00070003400170019c000b0020c00070004c001f001b40eb90003400070001c00290002c00110003400e90003400070001c002b000ac000d0005c000b0001c000702bb4001f00094000d0004400070013c001d0002c00670007c00ef0001c00070012402d7000340049002fc0007000bc0011000d400350027400070001c005300000000d0002c0199001ac00070001c001300074000d0004400250001c000b00034006700034008b001b400070001c00a3006bc009d0002c00070001c000d00434000d0054400c70001c00070011c000b002240017000f400290001c0007011a4014b000440013) (extra := [245899])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row245899
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row249589 : Good 249589 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk19_8279 : Span 19 8279 8337 := by
  apply block (n := 58) (bits := 0x5fc0071000f4001d007240007007ac011b00f94001f0002c000d0001c00430004400290005c00000077c00070001c000b0003401bb0003401850001c0059000d4000d0004400110002c00070001c010f0038c000d000bc00170001c000700034000b0010c000d0001c000700044006d00034001f0004c00070001c003b000a40071) (extra := [249589])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row249589
  · decide +kernel

theorem span19 : Span 19 87 8337 :=
  (join (join (join (join (join (join blk19_87 blk19_215) (join blk19_343 blk19_471)) (join (join blk19_599 blk19_727) (join blk19_855 blk19_983))) (join (join (join blk19_1111 blk19_1239) (join blk19_1367 blk19_1495)) (join (join blk19_1623 blk19_1751) (join blk19_1879 blk19_2007)))) (join (join (join (join blk19_2135 blk19_2263) (join blk19_2391 blk19_2519)) (join (join blk19_2647 blk19_2775) (join blk19_2903 blk19_3031))) (join (join (join blk19_3159 blk19_3287) (join blk19_3415 blk19_3543)) (join (join blk19_3671 blk19_3799) (join blk19_3927 blk19_4055))))) (join (join (join (join (join blk19_4183 blk19_4311) (join blk19_4439 blk19_4567)) (join (join blk19_4695 blk19_4823) (join blk19_4951 blk19_5079))) (join (join (join blk19_5207 blk19_5335) (join blk19_5463 blk19_5591)) (join (join blk19_5719 blk19_5847) (join blk19_5975 blk19_6103)))) (join (join (join (join blk19_6231 blk19_6359) (join blk19_6487 blk19_6615)) (join (join blk19_6743 blk19_6871) (join blk19_6999 blk19_7127))) (join (join (join blk19_7255 blk19_7383) (join blk19_7511 blk19_7639)) (join (join blk19_7767 blk19_7895) (join blk19_8023 (join blk19_8151 blk19_8279)))))))

theorem blk23_87 : Span 23 87 215 := by
  apply block (n := 128) (bits := 0x44000b0003401e70001c00070001c00170001400050003400070001c00070004c000d0010c00110001c00070001c000500014000b000ec00070001c002b0003400c10005c00250001c00070002c00050007c00a30001400070001c000d0011c0005000bc000b000f400070001c000d0001400110004c00170001c00070002c01b700014000d0001c00070001c001d01024002500304000b0001c0007000ac001300034069d000a400070005c058f0002c036d0003400070001c003b00724001100014001f0001c00070004c002f00074000d0001400070001c00070007c00170002c000d0004400070001c00250003400350009400130001c000b000ac002b0003400290001c00070001c000d00014001d0002c00070001c000700014000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_215 : Span 23 215 343 := by
  apply block (n := 128) (bits := 0x1c00070013c01b70031c000d0001c00070002c00110010c00250022c000d0001c000700014001d00034000b0005c00070001c003500124002b0003400070001c00070002c002f00014020b000ec00070001c0005000a4000d0007c000b0001c00110003400250007400130009400070001c001f0002c00970001400590001c00070031c003d00044004f0001c00070001c000d0004c0005000ac002b0001c001f00014000d0002c001d000d4000700034002900184004f0007c00070001c000b0003400050009400170001c00070001c003b00044015d0002c00490001c00470012400050007c00050003400070001c000b0010c000d0001400110001c003d0097c063d00fc4000d0002c0007000a4000500094001300014002f0001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_343 : Span 23 343 471 := by
  apply block (n := 128) (bits := 0x7400110001c00070002c00590012400050001c00070005c000d00ea4001f0011c000b0001c000700044000d0001400670001c000700034002b0002c02b300094001d0001c004f0003400170001400110001c00070001c006d0010c00050004c00290001c00350001400050002c000500034000700044005300014000d0005c00070001c000b004e4001300094000d0001c00070001c002b000ac00110002c00430001c000700014001f0003400050001c00070004c000b001ac0005000a400470001c001d0022c000d0013c00050002c000700164001f00014000d000d400130001c000700034000b0001400250007c00070001c00050013c002b000bc00070001c000d00074001f0004c003d0004400070001c000d00194000b0007c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_471 : Span 23 471 599 := by
  apply block (n := 128) (bits := 0x2c004f00574003d0001c002f0007c002900094000d000440007000740005000d4005300014001f0001c000700184004f0002c0017000ac00070001c00110007c0043001c400070001c000b0010c000d0090400130001c00070001c001d00094000d0002c00250001c0007000340277001940151000bc0007000ec000b0004c003d0012400070001c000d000140005000f400430002c00070001c00170007400470001400070001c001300014000b00044001f0013c000700094000500014002500394000d0001c00290007c010f0005c033d0004c00070001c00050014c000b00034006d0001c006b00994000d0027405cb0001c00070002c002b00044000d0001400170001c0061000340025000d4000b0001c00070001c003d000340005) (extra := [])
  · simp
  · decide +kernel

theorem blk23_599 : Span 23 599 727 := by
  apply block (n := 128) (bits := 0x1c001f00044013900014003b0001c000b00014003d0007c006d000a400070001c0083000f4006b0002c00110001c001f00094002b0007400250001c00070001c000b0013c00050004c000d0001c000700044006700034002f0002c00070001c00490031c00710003400070001c00070013c000b0007c00110001c00070001c004700014000d0014c00070001c0007000ec0025000ac000d0001c000700044006700034000b0001400070001c00650001400050003400050005c00070002c000d000bc00110001400130001c000700224000d000a4000b001fc00070003400250001405a70009400070001c00170002c00050004c002b0001c00070001c00490007c000500124000b0001c0007001b4001100014003b0003400070010c0013) (extra := [])
  · simp
  · decide +kernel

theorem blk23_727 : Span 23 727 855 := by
  apply block (n := 128) (bits := 0x1c00070001c000b005bc000d00014001d0001c00070003400110020c000d0002c00070001c002900034025f0013c00070001c000700014000b0005c0013000440007001b4000d0063400590001400070001c0007001ac000d0013c00050009400070003400110004c000b0027400170001c0007000340043016cc008b0007c00070002c0005001c400050004400070001c0013000ac001f0034c000b0003400070005c002f000ec0095000f400070001c00110002c008b00184000d0004c00070001c001f00034004300304000b0001c000700074001700034007f0012400070001c000d0002c00130019400530001c0007000ac000d0001400350001c00070011c019900094000d0005c00070001c000700034001d0002c01e70001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_855 : Span 23 855 983 := by
  apply block (n := 128) (bits := 0x1400050001c00070001c0005001b400490003400830001c000700394002f000f400050003400070019c001d00044000b0004c00070001c003b000140035000f4000d0019400070002c000500034060d0052c00110001c00170007c001300034000b0001c000700274004300074006d0003400070001c00070002c000d0009400050001c00070004c00050005c0029000ac000b0001c005300034004f0022c00110016400070022400710002c001d0010c00130001c000d000f40043000ec00170001c000700044000d00014001f001b400070001c00070009400050002c000d0011c00070001c00df000a4001100074000d0001c000b00014001f0025c00610010c00070001c001300c4c00050002c00670001c000700014000d000140005) (extra := [])
  · simp
  · decide +kernel

theorem blk23_983 : Span 23 983 1111 := by
  apply block (n := 128) (bits := 0xbc000d0007400a70001c00070002c00050037c000d0010c00070001c000700034004700014000b0001c0007000ac002b0016400050001400070001c000d0002c00110031c001d0001c00070001c003b0004c000500014000b0001c00430009400670007c000d0004400070001c00350002c02a10005c000d0001c001300014006500034008b0007400070012400110007c00890003400ad0001c000700014000d0002c00a30004c000700094004301204000d0004400070001c000b00034007f0011c000d000f40007001c400050003400130002c001f0001c00110005c007f000340005000d400070001c000b000ac002b0010c00290001c00590004c002500044001f0002c0007000340061000140017005d400070001c00070007c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1111 : Span 23 1111 1239 := by
  apply block (n := 128) (bits := 0x1c00470002c00830004400050007c00070001c004f002fc000500034000b0001c000700094000d000d400170001c0007002b4014b0002c000d0007c00070001c0007000340013000a4003d000bc00070001c001f0003400e50004c00070001c001d00124003b0002c00490022c00070004c000d0001400250001400110001c000b00994000d000140059000ac00070003400170025c00050002c00130001c00350004400290014c00050001c000700184000b00014002f0003400070001c0007001fc006d0004c00110002c00070001c0025000f4000d0009400070001c001f001fc000b0010c000d000ec00070004400130003402410007c00170001c0007000a400050003400490001c00070001c000d00014000b000d400070001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1239 : Span 23 1239 1367 := by
  apply block (n := 128) (bits := 0x20c00070001c00a300014000d00bd400130001c000700034005900184001100ea4006b0001c0007000ac002b0002c002f0001c00070001c02950004c00050003400430001c000b0005c00250001405770003400070001c003d000d4001f0002c00970001c0013000f400110028c000d0001c00070001c000b0003400170001400070001c000700314002b00034006d0002c00070001c000d000bc00050003400070001c002500014000b00094021d0005c00070001c00110001400130007400070001c000700034009d0001400050029c00070001c00050010c000b0004400490001c000d0004c001f000ac002b001b400070002c006100094006500014001d0001c001100274004f00014000b001c40007001ac001f0005c0005019fc000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1367 : Span 23 1367 1495 := by
  apply block (n := 128) (bits := 0x3400290004c00070001c000b000ec05bf00034001d0001c00070001c000d0007c00670002c002b0001c00070025c000d0004400430001c00070022c000b0013c000d0001400070001c0007000340005001ac00650002c00070004c0005000a400610011c00170001c000d0013c000b0016403130001c00070001c002f000440005005ec00130001c0007000d4000500014003b0001c00070005c000501d2c000b00014000d0001c00bf0007c00050004c023b0001c00070002c002900124000500034009d0001c00b500044001700a0c000b0001c0007000740013003c4000d0001400070001c002b0002c00ad000f400110001c00070001c013900034003d0005c000b0001c00070019c00950003400430001c000700044000d0002c0025) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1495 : Span 23 1495 1623 := by
  apply block (n := 128) (bits := 0x164000b0018400050001400070001c000700304000500014000d0002c000700044008b0004c00430007c000d0001c001d00014000b00034038b0001c00070001c00890011c00110003400250001c0013002d400710007c040f0019c0007000bc0053000f4000b0001400290001c001f00074003d0088c000d0004c00070002c006b00034002b002b400070001c004900194001100034000b0001c000700094000d00014001300184003b0001c004f0002c001d0007c001700044000700034009d003040757000a4000b0001c00070004c00050001400050028c00070025400110002c0047000ac007f0001c0007000140025000740067000340007000f4000500014000d0004400c70001c00c50010c01c90002c000d0001c00070014c0017) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1623 : Span 23 1623 1751 := by
  apply block (n := 128) (bits := 0xd400070005c003d0003400530004400070001c00070009400130003400250001c00070011c000d0038c000b0022400070001c0011000140017000ec004f0001c00070002c0067006c4001d0090400070001c000700034005900044000b0001c00070001c00490031c004f0005c00130001c00070002c001f001b40005000340007000ac002b0001400a300074000b0001c006700cac004f0004c000d0001c00070001c001f0002c0005000bc00950001c00070018401150003403010007c00070001c00130014c00050003400110001c00290005c000d0002c006d002cc00070001c002b000ac000d001fc00610001c000b00034004300a0c003d0034c00070001c001f0003400170002c00070001c000d0020c002f0009400110013c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1751 : Span 23 1751 1879 := by
  apply block (n := 128) (bits := 0x274014b0003400070002c00430004c00e90046c00070001c00890001400df000ac000b0007400070001c008b000340067000d400070001c00130002c00490003400d300094000700044000d000140005000ec000b0001c006101a8c000d0001400050004c00070001c00b30002c00110014c00070001c000700034000500254001f0001c00070001c00170003400130009400070001c000d0007c00050002c00c10010c00070007400350013c00bf0016400070001c000b0004c00110005c000d0001c00070007c00050019c007f0002c000d0001c003b0013c0049000a4006b0004400070025c000b00094007f0003400170001c0007000bc00b50001405950002c00070001c001100194000d0004c00070001c0007000f4000b00014000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_1879 : Span 23 1879 2007 := by
  apply block (n := 128) (bits := 0x2c001300224002f0001c0007003040011000f4004900094000b0001c000d002fc003d0001400050001c00070004c00290002c00050004400070001c00070005c00050007c000d0001c00070001c00950028c038b00014000d0001c00110001400050002c00e5000ec00070001c006d000bc00170003400070001c000b000ac001d0004400470001c0007000a400050029c000d0002c00070001c003d0018400050007c000d0005c00070001c000b0003400970001400070001c00070009400490007400250002c00070001c000d0004401b70045400530001c0017002b4000b000ac009d0001c000700034003b001fc00050001400110001c00070003400050057400130020c00070001c00050005c000b00034001f0001c000700044041b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2007 : Span 23 2007 2135 := by
  apply block (n := 128) (bits := 0x1c0007001b4001f0018400b50001c00070001c015100014000d000ac00350001c00130004402230002c000d0001c0007003c4001f0003400a7000a400250001c000b003a400050031c00110004c00070013c000d0001401b70002c00170001c0007002d400470037c026b0001c000700034000b0001400130007c002b0001c00530003400c70010c00250002c00070005c001f000d4001100034001d0001c00650004c000b0034c003d0003400070001c009701924000d000f400070001c000700014001700014000d0001c00070001c007f00034000b0007c00710001c009d0001400110003400050001c00070002c007f000a400050004c006d0001c008300014000d0011c000b0004400070001c007f013fc000d002cc00070001c001d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2135 : Span 23 2135 2263 := by
  apply block (n := 128) (bits := 0x1400070001c000b0003400050013c001f0004400070004c002b000ac003d0002c00070001c00590007c0053000f4006d000340007000bc000b0013c000d0019c00130001c001700c4c009700014000d0002c00070007c00a30003400250004400070001c000700124000b00034001f0001c000700074000d0005c006b003bc00070001c001100184000d0019c02d70001c0007000ec0013005ec000b00274002f0001c00b30003400050004400170001c00070002c001d0003400050028c004f0001c000d000d4001f0010c000b0001c00070001c000d000ac002b00194008b0001c00070002c01a50097c0013001640007001fc011b00044001f001c4000b0001c00070012400050009400490001c00070001c00170002c003b000340011) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2263 : Span 23 2263 2391 := by
  apply block (n := 128) (bits := 0x4406550003400070001c001300074000d00014002b0002c00070001c0005001c40107002fc00110001c000700034000b002cc00fb0004c0007000f40025001240005003c400070001c000d00044001d000a400f10001c0007001b4009d0007c000b0005c00070001c00070010c00a30001400110001c00070002c004f001640035000bc000d0001c00250004c026b00074000b00184000700044000500014000500034001f0001c00070002c00290001400df002d400070001c006d0007c000d00014000b0001c00c70005c00610046c001d0001c0007000ac002b0002c00c50004c00490001c00070007c002f0003400830001c0007000d4000d0022400170029c00430001c0007000a400110002c0095000740007000340065000140071) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2391 : Span 23 2391 2519 := by
  apply block (n := 128) (bits := 0x4c002500acc004700094000d0001c0007000ac00110012400170027400070028c001f001b4000b0003400130001c000701834000d00394004f0004400070002c007100314000d000f400070001c010d0034c00050004c000b0001c00070010c001100034002f0007c001d0001c00070002c0065000ac002b0001c00070001c000d00014006d00044000b0001c000700014000d0007c00050001c00070003400050002c00ef0011c00a70001c00110009400350005c0025000a400070001c0005000ec00050003400070001c00ad000bc003d0002c00130003400070001c00e500254000d001b400170001c000b00014052f0007c000d001fc00070019c00df0004c00250002c00070001c00070001400050003400290001c00070005c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2519 : Span 23 2519 2647 := by
  apply block (n := 128) (bits := 0x43c00070002c000d0004c00290038c00070001c000700274006b001b4000b0004c000700034000500044001f0001400250001c00070002c0005000140005003ec0007000740061000bc00130019c000b0001c003b000f4001f0022c0005000340007001c400590002c0017000d400070001c002b0004400050013c000d0001c000700094001d0011c001f0012400070001c00490022c00c10002c00110005c00070001c000d0013c0005003a400070001c000b00014000d016b400050001c000700044002900074000d0002c00070001c0017000340025000ec007f0001c00070001c000b0003400110001400070001c000d00014001300014007f0002c00070001c00970005c001d001ac00070001c000700014000b00014000d000bc0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2647 : Span 23 2647 2775 := by
  apply block (n := 128) (bits := 0x14000d00304000700194000500034002b000ac000b0001c00070007c001d0003407450001c0007002fc002f0002c000500434001f0001c000700014000d0004c008b0010c0007001ac00530007c000d0001400170001c00070003400250002c001f0004400070011c0013002cc002b000ac00290001c000b0007c008b0001400050025400070005c00110018400b50002c00070001c0007009ac0097000d4001d0001c00070001c000b00bbc000500044000d0001c00d30001400170016400130002c00070001c00c5003bc046900034002b0001c00110007c000b0020c010f000740007002d4004f0004c000d0005c00a30001c000700034009d00044002f0001c00070007c004700034000b0012400070001c001300464000500394001f) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2775 : Span 23 2775 2903 := by
  apply block (n := 128) (bits := 0x1fc01070004400050004c0007000ac006d000140005002d400070001c00070013c00290002c000d0009400070031400250133c00130010c000d0001c000b00bd400490003400650011c00070016400e30004400950002c00350001c00070004c000d0022c00050001c00070001c000b0005c000d0009400110001c0025000a4003b0007c000d0002c00070001c00050003403e50001400f10001c009700044000b0028c0017001c4000700224000d0014c00050004c00070001c001d0019c000d0001400110001c000700034004300094000b0001400830001c0029000340013000bc00050012400070002c00490001400050003400070001c003d00074007f00014000b0003400070004c00170007c00110010c00590001c00a70002c0043) (extra := [])
  · simp
  · decide +kernel

theorem blk23_2903 : Span 23 2903 3031 := by
  apply block (n := 128) (bits := 0x1c000b000340005000ac002b0019c000700074010d0003400110002c00070001c00070025400170004c0005000a400070001c000b000140005001b400610001c000700014001f00094008b0002c00070003400130009400050005c01010001c000700034000b0025c002b000ac00070037c001f00184009d0003400070001c000700194008b0001400290003400070001c00c100074000b0001400070001c0007000940059001ac000d0001c00070002c00110003400490007c00bf0001c00430005c002f00034000b0001c00070020c001f0004c001d00044011b0001c01190002c000d000a400050001c00070001c00ef000140017000f4000b0001c00110003400050010c003d0001c00070001c00430002c00530007400b30001c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3031 : Span 23 3031 3159 := by
  apply block (n := 128) (bits := 0x304003d0001c00110007c002b0001400170002c00070001c011b0010c00130001400250001c0007000ec000b00044000d0022c000700274002900034002f00bd400070001c00670004c004f00034001f0001c0007003ec00ad00014000b0003400d30001c006d0007c000d000ac001d0001c00070002c001700044000d0001400070001c00070003400c7000f4000b0038c00070007c000500034003d0004c00110001c000d0002c00470005c003b0007400070001c000d003c400350037c000b0001c0007000440013000ac000d0001c00070001c006b0002c001f010fc000d0001c0007000140005001c400110001c00070004c00050010c006d0003400070001c007f000f4000d0002c015d0001c000700044003d002d4000d000940013) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3159 : Span 23 3159 3287 := by
  apply block (n := 128) (bits := 0x25c000d000ac001d0001c000700034003d0004c006b0031400070004400c1000bc000b0001400e90001c000d0005c006d0019c00b30001c00070002c0013000ec0011000a400070001c00070001400250124c000b0001c0007004040005004dc001700014000d0001c00530002c0089000340049000d400070049400050019c000500034000b0001c001d001640011001b400130005c0007000f400250002c000d0009400430001c000700034000501744000d0004400070013c00df0003400a30020c003b0001c00170007400050002c01990001c00070001c000d0043c000500014001f0001c000b0010c003500094006d000bc00070003400050005c00050002c00070001c000700034001d0001400490004c0007003bc000b00014010f) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3287 : Span 23 3287 3415 := by
  apply block (n := 128) (bits := 0x2c002f000ac00130003400070001c00070001400530005c000b0007c00070001c001d00014000d002d400070001c00110002c006100014000d0001c00070001c00050003400430007c000b0001c00290010c00050004400050022400070001c000d0002c002b0009400470001c00250004c000d0013c01b10001c00070003400b50001400050004c00070001c00c10003400050002c00430001c00070001c042d00044001d0007c00070001c000b0001400130034c00670003400070001c00bf00094000d0002c00110001c00070014c00e30007c000d0001c00070004c000b0045400590005c00490001c001f0004400050003400050002c00070001c000d0001400670003400130001c000700184000b002b400110043400070001c0035) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3415 : Span 23 3415 3543 := by
  apply block (n := 128) (bits := 0x5c0007000340067002d400d300014000b0001c00070003400050012400110001c00070007c00130002c003d0003400070001c001701b4c004300094001d00034000700044008900094004700014002f0001c00070001401010002c000d0001c0007000ac002b0005c0011000ec01190001c000b0001400e50003400130007400070001c000d0028c00430002c00070001c006500094000d0001400170001c00070001c000b0004c000d0030400ad0001c0007000340011000bc010f0002c00070001c002b00034001f0001400070001c000d00274000b000d400a7000440007002cc004f001b400250011c00970001c003b00014001f00014000d0004c00070007400110037c000b001fc000d0001c0007000a4016f0003400050001c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3543 : Span 23 3543 3671 := by
  apply block (n := 128) (bits := 0x3400590001c0007000a400110009406490003400250001c00070004c000d0002c00050014c00070001c00470007c00df0004400070001c000b00034036d0019c0005003bc0007002b4015d0003400050002c00070001c000d0007c0005000ac002b0001c000700094000b003ec00b30004c001f0001c0007002d4004300044000d0002c00070025400050007c000500124000d0001c004900074000b00034004f001ac00070001c00050052c00830003401150001c00070005c0025000140061000a400070004c000500044000b0019400b50001c000700034001d009dc00530001c00070002c02d70003400170039400110001c000700184010d003c4000b0001c0007000bc000d000d4007f00094006d0001c00070002c000d0004c0029) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3671 : Span 23 3671 3799 := by
  apply block (n := 128) (bits := 0xac00b50001400170001c00070001c00130001400290002c000d0001c008900044038b0046c00050019400070001c000b0007400e30003400070001c0007016cc000d0001400110002c0007000d4001f00274000d0040400950001c004f000ac000b0007c00130001c000700044001700034001d0012400670001c001f000bc00050003400970001c00070001c000d0004c000b001c400070001c000700014000d0005c00130020c00070002c00c70001400b50007400070001c001300034002b0007c000b0001c00070001c0029000f4006b0003400170001c00070002c00110009400050003400070031c00050022c000d0041c000b0001c013d0004c000500014000d0004400070005c00650002c00130012400070001c013300014003b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3799 : Span 23 3799 3927 := by
  apply block (n := 128) (bits := 0x1c00070004c003500224001d0002c00070001c000d00014004f0010c00070001c00070005c000b00254003b0001c0007000340011002fc0061002d400070001c00070003400490052c00c70007400070025c003d00014000b00044002b0001c0025000f400650009400ef0003400070002c00050109c00fb0037c00290001c0011004540013004dc000b0005c00070001c00050003401cf0001400070001c00830002c00a30003400610001c00070004c005900094007100034000b0001c001700014000d0001400050007c000700074006d0002c008b000a400130001c000700034001f00d5400050012400070014c00490004400350010c00070001c000d001ac00ad0002c00250028c00070001c001d0018400050001400110001c000b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_3927 : Span 23 3927 4055 := by
  apply block (n := 128) (bits := 0x19c001f0001c000700014009d0005c000d0001c00070001c000500034000b003c400110001c001d0056c002900034001f0054400070002c003500094023b001ac00170001c000700044000d0019c000b0001c00070001c002b000ac000d00c4c003d0001c00070002c00050011c0011004f400070005c010f0004c000500184000b0001c000d00094000500014001f0001c000700044000d0002c006d002b400070001c0013004cc0017002d4002f000d400070001c0061000ac00110022c000d0001c0007000ec00490002c00050004c00070007c00d3001c400250003400070001c000b00014006700074001f0001c00070029c00050022c000d0002c00070001c00b50003400110016400470001c0007001fc000b00034001f000ac0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4055 : Span 23 4055 4183 := by
  apply block (n := 128) (bits := 0x7400050001400250001c000d00094001101444000b0001c00070034c000d0001400610007c002f0001c00170002c0005001b4000d0004400070001c000500014001d0004c000b0001c00070011c01510007c01150001c00070009400110002c00250003400070001c00350028c00130013c00050001c00070001c00050007c000d0004400c10001c0007002d400c70002c00170001c00070004c00a700034012500014008b0001c000b00014002500034009d0001c0007000ac000d00014010d0002c00130001c00bf0031c000d0004400a30001c000700034000b0007c0065000d400070001c00070003400470004c00050002c0007000f400170018400530009400070001c011b00314000b018ac00050003400070001c0013000440119) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4183 : Span 23 4183 4311 := by
  apply block (n := 128) (bits := 0x13c003d00014000d000bc000b0001c000700034001700014000d0007400070001c00050002c00250016400c70001c0007003c40133000340013002fc00070001c000d0029c011b0005c00110001c000700404000d0002c002b0007c00070003400050004c00050018400070001c000b00044002f0001400490001c00070001c00250028c00e50002c00070001c0013001b4026500014001100034000700074000b00304000d0001400530001c009d0005c004f000ac000d0002c000700044014b0003400050022c00070001c00470010c000b0003400970001c0007000bc001d0001400110007c00070001c000700014000d000ec00e90001c00070001c001f00224000b000f400070001c00070003400df000d400490005c00070002c0139) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4311 : Span 23 4311 4439 := by
  apply block (n := 128) (bits := 0x9400070001c0025003a400610011c00070001c000701b6400050002c001f00034000700454006d0066400430004c00070001c000b0007400110037c000d001c400070001c000500124001f0002c00070001c0025000bc00130003400670004400070007c000b00014016700274004f0001c008b00194000d000f4015b0002c00070004c0011001b4003d0001400fb0001c000700034000b0005c01510001c000700434000500094001f0004400130001c000d000ac00ef0007400950001c00070010c000d0073c000b0046c00170001c00110001400970004c000d0001c00070002c00b300464015d00014000d0001c0007002b4006700044000b0001c00070005c0013000a4013d0003400070001c00070002c002b000ac007f001b40007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4439 : Span 23 4439 4567 := by
  apply block (n := 128) (bits := 0x4400050001c00070001c006b000f4001d0002c00070001c00610003400430012400130001c00070001c000b000340005004cc010f0001c000d0001400050007c00050002c00070001c000d0004400170007400070001c00290022c000b000140071003c400070001c00050007c0043002cc000d0001c00130009400050020c00c10005c0007000d400a300254000b00034001d0001c003d00044003b004e400050004c00070002c04810031c000d004dc001f0001c00170014c0061002d4000b0039400070001c025f0003400130001400070001c00070002c00050013c001f0019c000700044000d0005c00050028c000b0001c00070004c000d001ac00350001c00070003400050002c00110001400290001c001d000340025001fc0017) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4567 : Span 23 4567 4695 := by
  apply block (n := 128) (bits := 0x1fc001f0005c00290002c00070001c00430001400110003400e30001c0007001fc000b000140061002b40007000ec001f0019c000d0037c00170001c00e9002fc00130001400b50001c000700094002b00034000b0010c00c50001c0095001840011000a400050016400070002c000d004cc00050007c00830001c006d004f4000d001c4000b00044000700034011b00014016f000f400130001c00490002c00170007c003d0010c00070001c0011000ac003b0029c000b0001c001f0001400290004c00890003400070001c00670002c000d0004400070001c0007003bc0649004cc000d0034c00070001c00130007400c10009400070001c001100014007f0002c00050001c00070001c000d0011c002b0003400070001c000b000a4000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4695 : Span 23 4695 4823 := by
  apply block (n := 128) (bits := 0x1c001100074000d0001400130014c00070003401cf00014000b0001401390001c00170003400250004400d30025400070002c01370004c001f0025c00070001c0007000ec001d00194000b0003400070028c00430005c000d0001400a70001c00130002c001f000bc000d0001c00070020c002500044001300094000b0001c00070037c00f10003400170004c0007005bc000d0002c001f0010c00110001c00070059c000d001b400050001c000700224003d0041c00130001400070001c005900034001f0002c001d000a400070056c002f0003400050001400070001c000b0004c0005000140011000d400070011c00170001400050002c00070001c00e5001fc000500544004f00074000700044000b00094011500124000d0001c00b3) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4823 : Span 23 4823 4951 := by
  apply block (n := 128) (bits := 0x4c00a30001c009700014001700034000b0013c000700044000d0039400290007400070001c00070002c000d000d400470001c0007000f400050010c00110005c000b0001c002500034002b0009400590046c00070004c00050002c000500014001d0001c000d004340083000140133003a4000700464000d000a400c100cdc00130001c00650007c00110002c014b0001c00070001c004f00094008900014000d0001c000b0005c002b0004c002b000440007000bc00050001400050002c003d0001c004f001c4009d00014001f0011c00070001c000b00014000d00314003b0001c001d0003400490018400250002c00070001c004900034001f0004400070001c00ef00274000b00034002b0005c00070007c000d001640005000d4002f) (extra := [])
  · simp
  · decide +kernel

theorem blk23_4951 : Span 23 4951 5079 := by
  apply block (n := 128) (bits := 0x14015b00044000b0001c000700014004700094000d0001c00070001c00530002c004900014000d0001c0011000bc000500034003d0001c00070007400050019c00c50003400070001c00130172c01510002c003d0018400070001c0017000d4000d0020c00070001c000b000940005000ec000d0004c00070001c001d00034004f0002c00290001c00070082c00610005c00e50001c00070001c000b0004400130034c01070001c002b000ac000d0011c00050002c00070003400050007400250019400110001c006b0004c000b0010c01750001c00070014c0067000f40005000a400070001c00710004400c10007c00050003400070005c067f001b4000b000bc00070001c0007000ac002501954000d0009400070002c01610007c0095) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5079 : Span 23 5079 5207 := by
  apply block (n := 128) (bits := 0x2d4003b00034006b001fc00710001c002f0005c00130002c00110019400070001c000d00014001f001fc00670001c000b001b400290016400250001c000700034003d000ac00170002c010d0001c0007000f4001f0007400e50001c00070001c000b0018400110003400130001c00070010c00890001400670002c00070001c001f0014c0185000ec00070001c0007000a4000b0004c000d0007c00070012400050003400e9000ac00070001c0017003ec001100034016f0001c0007004e400130010c000b0003400070001c00a70031c000d0028c00050004400070002c001f0005c002f0009400070001c00290003406d30025c000b001ac00070001c0011000340175000ac002b0001c000d0002c010f0019c00130022c00070001c000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5207 : Span 23 5207 5335 := by
  apply block (n := 128) (bits := 0x3400070027400110004c007f0002c00070001c00070007c003b00724000d0001c00070001c000b00034007f0004400170001c0013001ac00050003402950002c0007000ac000d0040400350003400070001c00110020c000b00014001f0004c00070005c002500014000d0031c00070001c01250003400c10004400490001c00070001c00a300034000b004f400590001c000d0041c00170046c0029000ec00070002c002b000ac00430013c00070001c001d0004c011500094000b0001c0007000d4008b0004400f10005c000d0001c00070002c00bf0003400050001c00070018400d3002cc001f00034000b0001c00070007400d3000a400430001c00070001c002b0002c000d0004c00250001c004700044001f0037c0049004cc0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5335 : Span 23 5335 5463 := by
  apply block (n := 128) (bits := 0x19c052f0002c0007000740005001fc00430183400070001c000d00044000b0007c00050001c00070004c00c500434003b0009400070001c00250034c0139000bc0011005740007002fc001d0005c000b0011c000d0001c0007009ac01370003400050001c00070002c0727000f400050003400b30001c00070109c00350004c000b0001c0007001b402f500074000d0025400530001c00070002c006700014000d000ac0007000a4001300034010f00014000b0001c00070054400fb0003400970001c0007005fc000d0002c001d0001400070001c0007003a400110038c00250001c0007000340017005d400430043c001f0001c003d0003400050002c00130004400070001c00050007c007f0007400070001c000b00014004f0005c001f) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5463 : Span 23 5463 5591 := by
  apply block (n := 128) (bits := 0x2cc00170009400050004400070001c007f00094000b0052c00070001c001300494002f00074000d0007c00070002c00110003400050005c00070001c0053000ac001f00034000b0004c00070001c000d0013c00050004400970001c014b0002c009501a14001d00634000700034001f001c4001300164000b0001c0011000340005000140107004540007000bc00430002c0061001ac00070001c00070004c002b0004400050003400070001c00350031c00250007c00070001c00070001400050002c000d0001c0007000ec008b0003400170019c004f0001c000b005bc004300034009d0001c0007003c400c70004400a30002c002f0001c001f00014000d000ac003d0005c00070001c000b000a4000d0059c00110001c0007000340013) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5591 : Span 23 5591 5719 := by
  apply block (n := 128) (bits := 0x1c0151000a40005002b4000b0001c00070004c000500014001f0003400110001c00890002c00050039400650003400070007c000500184000d0010c000b0001c0083000440005001b4000d0031c00070001c00170002c009700014003b0001c002900014004f0003400110001c00070001c00c100014001f0003400070001c001d00014000d0002c00c70037c000700044001300014000d0012400070001c000b00034001f0012400050001c00070031400470022c00110002c00170001c000d00074006b003ec00050001c00070001c000b00014001f0009400bf0001c0035000ec021d0029c00130002c00070005c000500014000500014000d0001c002b000ac000b0003400a30001c000700194003d0004c00050003400290001c00e3) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5719 : Span 23 5719 5847 := by
  apply block (n := 128) (bits := 0x34000b0001c00130005c000d002240029001b400070001c001d0002c000d003a400350001c00070003401670010c0005000440007004cc002b0007c00170038c00070001c000d005ec00050002c004f000bc00070001c001100074001300094009d0001c000b001940005000a4000d0005c00070041c00490001400ef0002c000d0001c01910004c00df0003400a70001c0007000f4000b000d4001d0003400070001c0011001b4015b0009400b30002c0007001c401390028c000d0001400070001c00430007c000b00044000d0001c00070001c008b0003400b50004c00070001c00070018400050003401190001c0007001ac000d000ec000b000ac00250001c01750009400130010c00170001c00070002c004300044000500124001d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5847 : Span 23 5847 5975 := by
  apply block (n := 128) (bits := 0x1400df000ec000d0001c004f003c400050002c0005001fc0007000a400f10004401b10003400130001c000b00014000d001ac001d0029c0007002cc006d0088c000d0002c00110001c018d0003400490004c00350001c00070005c000b000340005002d400070001c00a30004401850003400470002c00070001c000d0009404bd0022c00070001c001f00014000b0013c00110019c000700034002b000bc0283000f400650001c017b0043c00050001400530016400070004400130013c000b0005c00ad0001c0007000d400c70007c00130003400070002c00050025c00110019c00070001c00070013c012500014000b00124000700074002b0004c000500304016f0001c002f0002c00050003400970011c00070001c000d000f40025) (extra := [])
  · simp
  · decide +kernel

theorem blk23_5975 : Span 23 5975 6103 := by
  apply block (n := 128) (bits := 0x37c000d00094001f0002c00070001c00170010c000d000bc007f0004c000700034000b0079c00290045400e50001c0007000340011000ac002b0002c00070001c01010005c00130003400d30001c001d00094000b000140025000340007002b4006b0010c0107001b4008b0001c00c10004c00050088c000d0013c00070046c0011000a4000b0001400070001c000700074001f00034002b0031400070002c003b003bc00250004400430001c0007000f4000d00464000b0001c00070001c001f00014000d0004c00070001c00110002c001d0037c00050007c00070025c00170019400050109c000b0001c000d0010c001300044002b000940007000d4000d0002c009d0007c00070001c00590001400970005c000d0014c00070004c001f) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6103 : Span 23 6103 6231 := by
  apply block (n := 128) (bits := 0x2c00070010c0053005bc00050001400130001c0007006bc000b00034006700694000700094008300074014b0005c00f10001c002b0013c000d0004c001f000d400070001c000500044000b0037c00070001c00070003400050001400050064400070002c001300034001d0001400110001c000d0025c002500b14000b0001c00070001c000d00014010f0022c00290001c006d0002c002b00494001f0001c000700124000500014009700074000b0001c00070007c0035000340011000f400070014c00950002c001700034002f0001c00070011c000d000140005003ec00070004401330004c000d000a4001d0001c000700034002b0002c000d0005c00070001c011b0003400110001400b50001c000b000140061000340071005d40007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6231 : Span 23 6231 6359 := by
  apply block (n := 128) (bits := 0x7c001d0004c0007004dc000d00014000b0001400470001c001f00014007f0020c000d0001c00070002c0059006340013000ac000d0001c008b00904002900404000b000740007000ec00170030400050003400070001c00070002c00110007c000500614000700394023b0014c000d000d4000b0001c00650012401190005c0061000440007003a400050002c0043000ac002b0001c0007000a400050009400050001c00070029c000d0001400c70004c00170001c000700184000d0002c006b0038c00070003400ef000f4003b0004400070001c000b0003400130046c00430001c00070005c00350007c00a30002c00250001c001100094009d0030400050003400070004c000b00014000d0138400070001c00070007c001700044000d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6359 : Span 23 6359 6487 := by
  apply block (n := 128) (bits := 0x5c00b300694000b0001c00070031c015d0003401750014c00830001c001d0002c001f00044010f000bc00070001c000d000ac001700014000b0001c0007000f40097000140125000a400070003400130002c006d0001400070001c000700074004f0001400950005c00070001c00050004400050003400070001c009d0001400430002c00050003400070001c0067000ac002f0011c00110001c000b0028c001d000d4000d0001c00070001c001f00034025f0002c00070001c00070004400050003400250018400070001c000b0004c00530003401510001c000700224000d0007400110002c00070068c0005001ac002b0007c00490001c001300034000b000a400170001c000700044001f0066401610013c00070001c000d000140025) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6487 : Span 23 6487 6615 := by
  apply block (n := 128) (bits := 0x1c00070046c008b007cc002f0003400070004400050002c00130001400170001c007f01c24022300124000d000ac00070018400050025400110027401010001c00070004c01070002c00250001c00070005c0029002fc001f0003400350001c000b00014000d0001400610001c00070007c0043000bc000d0002c00530001c007100034001100304001f0001c00070001c000b0037c00250004c01670001c000d0052c00e5004f400050002c0007000a4000d0028c001f0005c001d0001c000700724000b0019c00890001c00070013c0011000d4003d00434000d0001c002f00014001f000f4014b0009400070004c006500544000b00034003b0001c00070001400e30022c03970010c00070002c0223001b4000d00e5c00130001c0011) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6615 : Span 23 6615 6743 := by
  apply block (n := 128) (bits := 0x4400290001c00170003400830002c018d0007400070009406070003400250054400070001c000b000ac002b000ac00050001c00070058400130005c00050002c00070001c010f001b4006500044000d0001c00070011c000b0034c006b000a4000d0001c00430001400250003400170002c00070001c00610007c01390003400070001c00070043c000b000ac00130001c000700074000500044000d0012400070001c004900034006d0010c0137002cc000700224002500034000b0009400110001c0007002d401b10003401af0001c00070002c000d0007c0005001b400070001c001300044000d00454000b0001c00070003400470030400970010c00670001c00070002c00c50005c00110004c00070001c000500074006100034000b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6743 : Span 23 6743 6871 := by
  apply block (n := 128) (bits := 0x1400130002c00070001c0119000a4000d0010c00110001c00070001c000b00014000d0005c007f0001c00070004c025900014000d0002c000700044001f0003400050009401c10001c000700a84000b0003401b70001c00070001c000d0057400110046c00c10001c002900314001d00014006d0001c000700034004900014000b0004c00070001c002b0005c00050009400050001c00070002c01a30010c0089000ec002f0001c000700014001100074000b0003400070001c010d0018400170016400710001c001f0002c004f00574000d0004400070004c00050003400df00394000b0001c00bf000ac002b00034001d0005c00070001c00110002c0005000f400130001c0007002b4000d0007c003d0049400070001c009d005d40133) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6871 : Span 23 6871 6999 := by
  apply block (n := 128) (bits := 0x3400110013c001d0037c00070001c002500644000b0011c0029003bc00070001c00130043c002b0004400070001c0007004dc003b0014c00050003400070001c001700dcc000b0007400430001c0011001640049005bc000d002fc00070002c00610009400e30029c00070001c000700014001f00034000b000d400070001c000d00304003d000ac001d0001c00070002c000d003c400050001c0007001b404b10004c00ad00394000b0001c0007000340005000140025000ec00070001c00d30002c00650025c00070001c000d005fc001f0059c00c10027400070005c000d0010c004f001c400110001c000700014002f0002c008b0004c00070001c00fb000140061008ec000d0001c000b00044001700034009d0007c00070001c003d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_6999 : Span 23 6999 7127 := by
  apply block (n := 128) (bits := 0xbc00070034c000d0007c000b0003400a70001c000700044000d0073400650001c00070002c01070082c00170001400070001c0035000340101004cc000b002b400070001c004f00034003b00614001f0001c000d0002c0005006c401990005c000700044000d0007c002f0004c000b0001c004f0039400890001401610001c00070028c002b0002c001100014000d0001c00170007c00130069400530043400070001c001d0018400590003400070001c000700014000d0002c00050001c00070004c026b0005c000d005ec00070001c000b000bc001100014001f0009400070001c002500034002b0002c00130001c00c5003040139002d4001700044000700194000b0001400710001400070001c000700014000d0004c00430002c0007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7127 : Span 23 7127 7255 := by
  apply block (n := 128) (bits := 0x14000b000440007000940013001fc00670007c000d0001c00070002c000500034002b0001c0007001ac0011001fc002900034000b0001c005900394001d0007c00ef0001c00070005c00050002c000d0004400df0001c001f0019400250025c00130022400070001c00050003400050052c00070001c0011018ac00170002c00b5000ac00070001c000d0004c0005000f400070001c000b00254000d00044003d0001c00070003400250046c015d0002c00070001c001300034000500014001d0001c00070010c000b0007c00050003400070001c015b002d40005000d400050002c0007000ec00290004400bf0001400070001c00070019c000b0007c000d0007400070001c033d003ec00130013c00110001c00070005c006b00034015d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7255 : Span 23 7255 7383 := by
  apply block (n := 128) (bits := 0x4c001f002cc0005002d400070001c000d0002c009d0007400110001c0007000ac0043000f40005001b400070003400250005c001f0040401330001c00070004402b30002c00050019c0007001c400890027400050004c001d0001c000b002fc001f0142c00110003400070049400050013c000d0002c003b0001c016f00124001300094000d0001c000700044000b0016400050019c00290001c01390013c00df0003400050002c00070004c003d0001400110003400070001c0007000f4000b0072400050001c00070001c001700094017f0070400130001c001d00034002b000ac002b0001c00070001c001f0031c000b000a400070001c000d000ec00110004c002f0001c00070002c0167000d400830001400070001c000700074006d) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7383 : Span 23 7383 7511 := by
  apply block (n := 128) (bits := 0x1c00250001400110002c000d0001c0007000bc00430003400050005c002b0001c000b0007c000500034013d00044000700074000d0045400470002c00070001c018500014000d0001400130001c0007000d4000b00094000d0013c01150001c0007000340061003bc001f0002c00070001c001d0004c00e500044002f0001c000d0005c000b001ac00050001c00070001c008b002b4001f0072400070001c0011000a400050001400250010c00070007c000500074000b00014000d0001c00070058400050004400350004c00070002c00b500194017b0003400c50001c002b000ac000d000bc000b0005c000700304004300544000d0027400490001c00290002c00250028c000d0020c00070001c00530003400fb0025c000b0001c0017) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7511 : Span 23 7511 7639 := by
  apply block (n := 128) (bits := 0x2c00070001c000d0038c001d00694020b0001c00070013c000b00044002b000ec00070001c008900094042d0007c00ad0002c00070001c00170001400e50004c000d0001c000700014000b00074003d000a400070001c0043004dc00c10003400070001c01990004400130005c00050001c00070001c00590022c000b001b400070001c00070003401cf0007c0011001c400070002c018d00034004f0010c00170001c003b0001401cf00184000b0001c000700044000d0007c00530034c00130001c00070002c002f0012401e7000740007000340025000f40011000ac000b0001c000700034014b0004c00050001c000700274018d0002c003500574001f0001c00830019c0017000a401b10003400070001c00130025c01af000940007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7639 : Span 23 7639 7767 := by
  apply block (n := 128) (bits := 0xa4000d0012400590001c000700034000b0022400d30018400070001c01c900034001700014001d0001c00070045400110046c00130007c0007002d4000d002cc000b010fc00070001c0007000f400250001401150004400070002c00290004c008b002fc00530001c006500034000500014000b0001c0007000ac001100014017b00464004f0001c00130002c00ef0010c00b50003400070011c0025003a4000d00044000b0001c001d000bc000500124000d0004c0007000a4003b0002c00050007c00070001c00110001400a3000340005005fc00070001c002b000ac00130003400970001c00df00074000d0002c00170001c00070001c00f10020c000d0001400070001c000b0003400c70001400050001c00070001c00050003401a3) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7767 : Span 23 7767 7895 := by
  apply block (n := 128) (bits := 0x740005019fc000b0003400170001c00530037c002b000ac00a30003400070002c0025000bc000d0004c015d0001c00c700404009d00614000b0001c00070005c001d00044010d0022c00e30001c00070002c001300034001f000f4000700164000d009940005000a4000b0001c003500274000d00094002b0011c00070004c00490002c001f0012400070001c002f0003400050018400050001c00070001c016f0003400050005c00130001c000d0025c001f0002c00110001c00070001c000d004f4001d0013c00250001c000b00094003b0004c000d000ac000700044010f005ec003d0002c000d0001c00070001400a70013c0083000bc000700254000b006c400110003401610001c01df0005c001f00014006b0002c00070009401d3) (extra := [])
  · simp
  · decide +kernel

theorem blk23_7895 : Span 23 7895 8023 := by
  apply block (n := 128) (bits := 0x19400070001c002f001b400110001400070001c002b0002c00050007400130001c00070001c00050005c004f00664000b0001c000d000140005001fc00050001c00070001c000d0002c0119006ec00070001c006b0001400110011c00170001c0007000ec0005000f4006100274000d0001c0013000ac01750002c00970004400070001c00ad00014015100034001f0001c000b00094000d0029c00250004c00070018400110007c000d0002c00070001c0007003bc00590001401390001c00070001c000b0003400130004400950001c00e90007c002b00634002f0002c00070001c000d00494003b0082c00b30001c00110004c000b0005c00470012400070003400490172c00c10001400430001c000700694006700044001f003c40007) (extra := [])
  · simp
  · decide +kernel

theorem blk23_8023 : Span 23 8023 8151 := by
  apply block (n := 128) (bits := 0x6dc00050001c00070001c001f0002c002b0003400070001c00710009400f10004400290001c000700434009d00584000d012c4006d0001c013d0011c00130002c00a70001c00070025c000500034052f0007c002f0001c000b000d400df0003401f30001c00070004c000d0004400250002c002b0001c001d0005c000d000a40005001ac000700034000b0038c00050001400110001c001f0003400050025400050002c00070054401750001400170031c00670001c000700044000b0004c05110003400070001c016f00014000d0068c00350001c017f0073c00290007c000d0005c00070001c00130028c000b000f400070001c00070073c001d00034003b0073400070002c000d0022400050016400070001c0017001c4000d00094000b) (extra := [])
  · simp
  · decide +kernel

theorem blk23_8151 : Span 23 8151 8279 := by
  apply block (n := 128) (bits := 0x4cc00670002c00130001c000700034001d00464001f0001400070001c000b00034035b0079c00050013c0007000a400170004c00110002c00070001c0007001fc00250001400050003400070001c000b0007400610013c00070001c0013001b401390005c000d0002c00070001c0095000ac001f0001400070001c000700014000b0003400530004c0007000d4000d000ec001d0009400170001c00a300164000d0001400490004400070012400c50056c000b00014014b0001c00470003401910001401510001c00070002c001100704002b0007400070001c000d0004c00d30020c000b0007c00070019c017b0009400430004400890001c00070002c00170028c0035003a40007000bc003d0027400050007c000b0001c0011000f40005) (extra := [])
  · simp
  · decide +kernel

theorem blk23_8279 : Span 23 8279 8336 := by
  apply block (n := 57) (bits := 0x70001400050004c000b0001c00070001c00a30005c00650003400110001c01a50002c000d00e2c01150001c0007000ac001300664000d0046c000b0001c00070004400430001400170014c00070007400290002c00590001400bf0001c00070025c00c10003400110029c000700094000d0001400b500014003d0001c008b) (extra := [])
  · simp
  · decide +kernel

theorem span23 : Span 23 87 8336 :=
  (join (join (join (join (join (join blk23_87 blk23_215) (join blk23_343 blk23_471)) (join (join blk23_599 blk23_727) (join blk23_855 blk23_983))) (join (join (join blk23_1111 blk23_1239) (join blk23_1367 blk23_1495)) (join (join blk23_1623 blk23_1751) (join blk23_1879 blk23_2007)))) (join (join (join (join blk23_2135 blk23_2263) (join blk23_2391 blk23_2519)) (join (join blk23_2647 blk23_2775) (join blk23_2903 blk23_3031))) (join (join (join blk23_3159 blk23_3287) (join blk23_3415 blk23_3543)) (join (join blk23_3671 blk23_3799) (join blk23_3927 blk23_4055))))) (join (join (join (join (join blk23_4183 blk23_4311) (join blk23_4439 blk23_4567)) (join (join blk23_4695 blk23_4823) (join blk23_4951 blk23_5079))) (join (join (join blk23_5207 blk23_5335) (join blk23_5463 blk23_5591)) (join (join blk23_5719 blk23_5847) (join blk23_5975 blk23_6103)))) (join (join (join (join blk23_6231 blk23_6359) (join blk23_6487 blk23_6615)) (join (join blk23_6743 blk23_6871) (join blk23_6999 blk23_7127))) (join (join (join blk23_7255 blk23_7383) (join blk23_7511 blk23_7639)) (join (join blk23_7767 blk23_7895) (join blk23_8023 (join blk23_8151 blk23_8279)))))))

set_option maxRecDepth 4096 in
theorem row2729 : Good 2729 :=
  row_sound (cs := [[601], [601], [29], [101], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row3119 : Good 3119 :=
  row_sound (cs := [[61], [61], [281], [61], [661], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row3329 : Good 3329 :=
  row_sound (cs := [[41], [41], [197], [41], [89], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row3989 : Good 3989 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row5279 : Good 5279 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row6329 : Good 6329 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_87 : Span 29 87 215 := by
  apply block (n := 128) (bits := 0x1c00070001c00d300000000d0009400110001c00250002c001d0009400490001c0007000bc00610004c001f01bc4000b0001c000d0004400290087400130011c00070007c000d0002c0035000f400070001c00130018400000007400110001c00070005c00a300094000d0013c000d0001c0007000ac002b0002c01b10004c000700044001100034001f00034002f0001c000b000a4001700094001d0001c00070001c000d0010c000d0002c00070001c000700034001f0000000250001c0007000d4000b0003400490005c00070001c00070004c003b000ac002b0002c00070001c000d000f4001f0000000070001c0029009ac000b000bc00000001c00070003400c70003400250090400070001c000700034001f00000000d000440007) (extra := [2729, 3119, 3329, 3989, 5279, 6329])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row2729
    · exact row3119
    · exact row3329
    · exact row3989
    · exact row5279
    · exact row6329
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row6899 : Good 6899 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row7589 : Good 7589 :=
  row_sound (cs := [[73], [73], [73], [73], [73], [73]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row7829 : Good 7829 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row9689 : Good 9689 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_215 : Span 29 215 343 := by
  apply block (n := 128) (bits := 0x340043000d400070001c04bd0002c142100034002b0001c0017001c400130011c038b0004400070001c006d00000000d00184001d0001c000700094021d0002c000d000a400070004c001100034001d0003400430001c000b000f400250003400df0001c0007000ec000d00094000d0002c00130001c00070007c0035000d400170014c000700034000b00034002500074001f0001c00110012400610004c00290002c00070001c033d0007c004f0003400070001c001d00000000b0004400470003400070001c001300000000d0019c00070001c002b0007c002f0031c000d0009400070001c00170010c000b0238400070001c00070007400650003400000001c00070002c000d0004400610003400070001c000700274000d0005c000b) (extra := [6899, 7589, 7829, 9689])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row6899
    · exact row7589
    · exact row7829
    · exact row9689
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row10739 : Good 10739 :=
  row_sound (cs := [[241], [241], [421], [241], [397], [241]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row11519 : Good 11519 :=
  row_sound (cs := [[41], [41], [757], [41], [397], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row11969 : Good 11969 :=
  row_sound (cs := [[73], [37], [29], [73], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row13469 : Good 13469 :=
  row_sound (cs := [[41], [41], [673], [41], [1453], [41]]) (by decide) (by decide +kernel)

theorem blk29_343 : Span 29 343 471 := by
  apply block (n := 128) (bits := 0x11c00170002c00650001c000700034001f0004400250016400070001c000b0003400c100b5c000d001ac00070014c000d0000000590002c00110001c001300184008b0003400430003400070001c000b00164002f0007c00070001c000700044002500574000d0002c00070001c001f00124002b000ac00070001c0007000ec000b0003400110001c00070001c000d0007400130003400070001c001f0005c000d00000000d0001c0007000440035000d4000b0009400070001c006700034003d0003400000001c00070002c0755000340011000ac00070001c000d0010c06cd0007c000b0001c000700194000d0013c003d00b1400070001c00070002c000000094003b0005c00070001c03f10007c000d0004c000b0001c00610013c0011) (extra := [10739, 11519, 11969, 13469])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row10739
    · exact row11519
    · exact row11969
    · exact row13469
  · decide +kernel

theorem blk29_471 : Span 29 471 599 := by
  apply block (n := 128) (bits := 0x1c00070003400130003400670001c00070001c000b018ac001f0003400070001c000700044000d00074007f0002c00070004c0025000bc00430009400070001c000700034000b00124007f0004400070001c001700034006b000a400130001c000d05854003d000d4001d0001c0007000ac0011000f4000b0003400070001c00470003400610004c000d0016400070002c0053000ec032b00044000d0001c002f00574001f00034000b0007400070001c0013001b400290003400170001c00110002c000d0007400130001c00070010c002b00094000d0013c000b0001c00350003400b500044000d0007c00070005c00890002c27550003400070001c003d00394001f000340013000bc00070001c000d000a4006d0007c003b0001c0007) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row18329 : Good 18329 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row18749 : Good 18749 :=
  row_sound (cs := [[2917, 1459], [73], [29], [1201], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row19379 : Good 19379 :=
  row_sound (cs := [[421], [109], [109], [421], [109], [113]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row19709 : Good 19709 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

theorem blk29_599 : Span 29 599 727 := by
  apply block (n := 128) (bits := 0x1c4001d0001c00250005c000b000ac000d0001c000700224002f00164011b00124000d0001c0013001840043001fc006d0001c00070001c025f00044000b0003400070001c000707bf4006d001fc001f0004c00070002c000d00094000d00f9400110001c00290007c001d000ac000b0005c00070001c02410003400130003400650001c001d0002c001100034018d0001c00070013c000d000d4019900000000b0001c00170004c000d000ec00110001c00070003400000002c067f0012400070001c004900074060d00184002b000ac00070004407510005c001f0003400070001c005900000063d0002c002f0003400070007c00d30014c00110004c00710001c000b00000001d037f4000d0020c00070001c00b500034004f0002c0029) (extra := [18329, 18749, 19379, 19709])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row18329
    · exact row18749
    · exact row19379
    · exact row19709
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row22259 : Good 22259 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row23909 : Good 23909 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_727 : Span 29 727 855 := by
  apply block (n := 128) (bits := 0x34000b00034003d0001c002b000ac007f0003400290001c00070002c000d007cc00710013c00170001c001f00094007f0043c000b00184000700034003b0003400470007c00130001c00070002c00110013c00350001c00070005c000d00074017b00034000b0001c0007000ac002b0004c00590003400070001c00670002c00250000000070001c000700e5c0017000f4000d0001c00070001c001100034001d0014c00070001c00070003406790002c015d0010c00070001c000d0019400110004400070001c000b000d4000d000bc000d0009400070001c0025002d4000d0002c00070001c00110003400950003400130001c00070001c000b0007c000000664004f0001c000d000f4000d0004400610002c00070001c003d0004c0115) (extra := [22259, 23909])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row22259
    · exact row23909
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row26699 : Good 26699 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row28949 : Good 28949 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_855 : Span 29 855 983 := by
  apply block (n := 128) (bits := 0x940059000f4000d000ac00070001c00130002c003d00044000d0001c0007000a4004700034026b00000000b0001c0007001fc001f00034001d0004c00070001c000d0002c003d000bc00070001c0007001fc000d0010c06fd0001c00070001c00a3000440013000ac002b0001c00070003400490002c00170007400070001c01750003400350004400110001c000b0004c001f0007400290001c0007000f4006d0022c00130002c00070001c000700044002f0019c000d0025c000700254000b0011c00c70028c000d0001c0007000f400000003400110002c00070022c0017004e400610003400070001c000700184000b00094009d0001c000700044000d0020c000d0007c00530001c00070003400130005c000d001240007000bc001f) (extra := [26699, 28949])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row26699
    · exact row28949
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row29819 : Good 29819 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row30029 : Good 30029 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row30449 : Good 30449 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row32939 : Good 32939 :=
  row_sound (cs := [[281], [281], [113], [281], [89], [113]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row33029 : Good 33029 :=
  row_sound (cs := [[61], [61], [29], [61], [89], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row33149 : Good 33149 :=
  row_sound (cs := [[41], [41], [29], [41], [157], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row33179 : Good 33179 :=
  row_sound (cs := [[349], [349], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

theorem blk29_983 : Span 29 983 1111 := by
  apply block (n := 128) (bits := 0x1c000700044002b0002c00000000000070001c000d0000006790012400000001c0007001ac00250195400110005c00130001c007f001b4001d0002c001f000d400070001c00b30010c004915244000d0001c000b0007c02c50004c01c90001c00070001c0071000ac003b0002c00070001c000700044001100094004f0001c00070007c000b000a4000d00a8400950001c00070005c0e210010c000d0002c00070011c02dd00034004f000f400070001c005300274000b00034003d0001c000700184000d000940017001b400250001c000700094001d0000000130001c00070003400290187c000b0004400670001c000700034001f0000000830005c00070002c000d0004c00000003400070001c001100044006b00074000b000340007) (extra := [29819, 30029, 30449, 32939, 33029, 33149, 33179])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row29819
    · exact row30029
    · exact row30449
    · exact row32939
    · exact row33029
    · exact row33149
    · exact row33179
  · decide +kernel

theorem blk29_1111 : Span 29 1111 1239 := by
  apply block (n := 128) (bits := 0x2c002b000ac00070001c004f000bc000d0007400070001c000b000340097000f400490004c00070001c035b00034003d0002c00070001c004f0010c00670004400110001c00070001c000b0009400130025c006b0001c000718424005300254006d0002c00070003400df00304001d000d4009d0001c002f0004c000b0005c003b0011c0007001c400670004404450019400290001c0007000940ce500cf400250003400070001c003d0022c000b0007400110001c0007000f4000d0013c000d0001c00070002c002b0003400490004c001f0001c000700044050b00034000b000bc00070005c00350013c0025000a4001d0001c006d0002c000d0004400110001c0007000ec00610124c000d002d4000b0001c0007000340017002b414a1) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row40169 : Good 40169 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row40739 : Good 40739 :=
  row_sound (cs := [[39181, 11], [37], [37], [2801, 3], [37], [421]]) (by decide) (by decide +kernel)

theorem blk29_1239 : Span 29 1239 1367 := by
  apply block (n := 128) (bits := 0x5c002b000ac00110007c00070001c000b000ec00000003400130001c009700094001f0003400250002c00070004400950027400170007c007f0001c003d00000000b0004c000d0007400070001c001f0003400110082c00070001c000700034002b00034002b0005c00070001c00130043c000b0019c00070001c00070010c000d001ac000d0001c00070002c00e5144d4008b0007c003b0001c0017000340011000d4000b0013c00070001c001f0003421b5008ec00ad0001c000d0002c00250014c00130004400070007400650005c045d0013c000b0001c001f000340029002fc00a30022400070001c00110002c000d002cc000d0001c002900a0c03010003400170001c000700164001d0003400670003400430001c0013000ec000d) (extra := [40169, 40739])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row40169
    · exact row40739
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row41549 : Good 41549 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row44159 : Good 44159 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_1367 : Span 29 1367 1495 := by
  apply block (n := 128) (bits := 0x1c00070031c000b00af4000d0004c00070007c024100184000d0004400170001c001d000340065000ec001f0001c00070001c000000034000b001fc002f0001c000d0011c002500074003d000a400070002c00bf001b4001f000f400350001c002b0004c001100044000b0014c00070010c00650012400b50022c000d0001c00b30002c001700034001d0001c00070001c00250028c06a100034000b0001c0007000f4001d000bc00290001c00070001c006b0002c000d0004c00070001c0007000ac002b00d54000d001c400070001c00890003400350003400110001c00070abc400130002c004f0001c00070001c000d00094000d0000000070001c000b00044000d000a4004300194000700034002f00124004f0002c00490001c0007) (extra := [41549, 44159])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row41549
    · exact row44159
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row47279 : Good 47279 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_1495 : Span 29 1495 1623 := by
  apply block (n := 128) (bits := 0x2d4000d0001c0017000440011002cc35810001c00070002c00250007c00430003400070001c000700164000d0004c000b0001c00070001c000d0005c000d000ec00070001c00a30002c006700124000d0001c000700044001300034002b000ac000b0001c0007000f400000009400170001c00070001c000d0002c001100074006d0001c00070046c002f0096400350001c00070003407090019c008b0009400070001c00070007c00430002c00130001c0007000a400a700094011500224001d0001c000b000940011003940d790003400070001c00170004c000d0002c00830001c00070019c000d00124000d000440007000bc000b000340043005d400610001c0013000d400350003400250002c000700094001100304001f000340007) (extra := [47279])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row47279
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row49409 : Good 49409 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

theorem blk29_1623 : Span 29 1623 1751 := by
  apply block (n := 128) (bits := 0x874002f0011c00290001c00070002c007101b34112d000740007000340011001ac00130005c000b0001c00df0003401cf00184000d0019c00070001c001f0002c02a10004400070001c00070004c10390007c00490003400070001c002b0029c000d000a4003d0001c0011000bc000d0002c000d0001c00070001c00530003400590007c00c10001c000b0005c004f0003400250001c000700074000d0034c00650002c00470001c0089001b4000d0007c00f10001c00070001c000b000ac00170031c00070001c00490003400130027400670002c00070020c001d0004400250ca3400070001c000d00000000b000f400950005c00070004c000d00274003d0028c00110001c00070025c00ad001c4006b0001c00070001c11c500074000b) (extra := [49409])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row49409
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row53549 : Good 53549 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row53759 : Good 53759 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk29_1751 : Span 29 1751 1879 := by
  apply block (n := 128) (bits := 0x1c00350002c00a701a1400110001c005900094001f0003400250001c00070001c00c70030400530003400070001c008b00044000d0002c000d0001c00070001c001300094000d0010c004f0001c000b000340029003940011000ac00070001c007f0003400250002c00070001c000d00124001d0005c004f000d4000700044000b000f400470031400070001c009d00bd402090022400130002c00070001c00490025c0011002b4000d0001c000700184000b00074144d0007c00070001c00250004c00000003400070001c00070013c008300000006d0016400070005c00430014c000b0007c00070001c001300034001100634001d0001c00070002c001f0003400890009400070001c0025004cc001700034000b000440007000ac000d) (extra := [53549, 53759])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row53549
    · exact row53759
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row57119 : Good 57119 :=
  row_sound (cs := [[61], [61], [29], [61], [613], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row58199 : Good 58199 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row59399 : Good 59399 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_1879 : Span 29 1879 2007 := by
  apply block (n := 128) (bits := 0x1c00070001c004f0007c00130003400070001c000b0022c01e70018400290004400070001c001d00f1c00170002c000d0001c00350004c00250010c00000001c0007001fc000b002cc00590003400070001c0071000ac002b000ac01330002c00070001c004700164000d0004400970001c00070037c000b000a4001f001ac0007000ec002500034009d0004c001d0001c00110007c000000034002f0001c00070001c000d0019c000b000d400070001c0007003c4001300044002b0001c00070002c00ef0005c00a30020c00e50001c004300034002900094000b0001c00070004c067f0009400000003400070001c00070002c0061000340017000340007001b400d300044001f000f4000b0001c001d003040049000ac000d001240007) (extra := [57119, 58199, 59399])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row57119
    · exact row58199
    · exact row59399
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row62189 : Good 62189 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row63659 : Good 63659 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_2007 : Span 29 2007 2135 := by
  apply block (n := 128) (bits := 0x4c000d000f400070001c000b0003400110007c00170001c0007001b400000003407270002c0007000a4000d0010c000d0045400110001c00070025c000b0007c001d0001c000700034022d004e40049001b400070001c00e300044001100094006100254000700074020b00224000b0003400650001c00070028c0017000bc00110003400070002c17e100000003d00bd400070001c0007000ec01330007c000b0031c000700044001d0004c006b0005c00250001c002b0002c00b50003400590001c00070001c000d0007c00110029c000b0001c001300994000d000d40067000a400070011c002f0002c000d1042400530001c00070003400490022c00250004c000700094003d0003400c50f874001f0001c000d0005c00110002c003b) (extra := [62189, 63659])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row62189
    · exact row63659
  · decide +kernel

theorem blk29_2135 : Span 29 2135 2263 := by
  apply block (n := 128) (bits := 0x74000b0013c00970003400070001c0025000f4000d001c400070001c00070004c001100044000d0001c00070001c00670005c000b0d24400070001c00070031c001d0003400110004400070002c0059000ac002b0003400890001c00bf0013c000d00094000b0001c00070001c001100314000d0004c00a70001c00070002c00ad0007400250001c00070001c001f000a400e900044000b0001c000d003040013003c401c90018400070001c000d0002c002b000ac00430001c00110020c00df001b4001d0011c00070004c0017004e400250007c000d0001c00b5001ac00250002c004f003c40007003bc00290027400c10003400130001c000b002b4000d0005c062b00074000700394000d000d4000d0002c002b0001c001f00034008b) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row68909 : Good 68909 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row69929 : Good 69929 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row70379 : Good 70379 :=
  row_sound (cs := [[181], [37], [37], [101], [37], [181]]) (by decide) (by decide +kernel)

theorem blk29_2263 : Span 29 2263 2391 := by
  apply block (n := 128) (bits := 0x1c000700034004700194001f0001c00070002c00130003404fd0005c00070001c000d0007c00e500404000b0001c00070001c000d00044001f0003400070001c003b0002c005300694007f0001c00070007c001300874002500044000b0001c0007002d400000019c00130001c00070001c004f0002c01f30003400070001c000700044000d000000025001b400070001c000d0004c000d0038c00290001c004f0012400250002c00110009400070001c002b000340017001c400070001c000b00404001f000ec00350001c000700044000d00000000d0002c00070001c001d04b44000d0028c02410004c000700034000b0025c0011000a400070001c00250014c00670022c000d0002c000700304002b000ac0013000bc00070001c0017) (extra := [68909, 69929, 70379])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row68909
    · exact row69929
    · exact row70379
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row72089 : Good 72089 :=
  row_sound (cs := [[181], [37], [37], [181], [37], [181]]) (by decide) (by decide +kernel)

theorem blk29_2391 : Span 29 2391 2519 := by
  apply block (n := 128) (bits := 0x3400070001c00070002c0035000d400b30001c00070001c000d00074000d00184000b0001c002f000340025000f40089002b400070007400170002c003d0003400070001c0065000440011001fc002b0001c00070041c000d0007c004f0004c00070001c0007087d4000d0002c001100044000700034001d0012400c10009400070001c000b0011c0013000a4000d000bc00070001c0011015dc00430002c00170001c0007000a4009d0014c002b0003400070004c000b00074000d0004400070001c0007003a4010d00094000d0002c00070005c009d000340071000ec00130001c00110007c000b00034008b002fc00070025c00c5003c4001d0028c00590001c002900000000d00044000d0013c00070001c001d00124000b001640049) (extra := [72089])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row72089
  · decide +kernel

theorem blk29_2519 : Span 29 2519 2647 := by
  apply block (n := 128) (bits := 0x2c0bb90007c00070001c000700034001d000440397003bc000700224001f0031c00170003401010001c000700d54007f0002c00df000340007000f40035000d4000d00a3400070001c000b000ac007f00074000d0005c000700314014b0004400bf0002c00070001c000700034003b00034002f0001c0007001ac000b0004c006d0019400110001c00170019c000d0007c001d0002c00070001c16ed00184000d34ec400250001c001300034000b000ac0029000d400070001c39410005c00970007c003d0001c000d0013c000d0004400110004c00070019c00e3000bc000b001b400070001c00a70003400c10007c0017000ec00070002c0011001c400130034c000d0001c0047003a400b5000a4000b0034c00070001c00250007c0011) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row79589 : Good 79589 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row79829 : Good 79829 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_2647 : Span 29 2647 2775 := by
  apply block (n := 128) (bits := 0x44000d000a400890018400170001c000b00ca4000d001b4011b0001c0007001c400490009400110002c001d0001c00070003418c100034003d0001c00070005c000b0003401070004c002b0001c000d001fc001f000bc00d30002c00070028c002900274010f0003400070001c003500094000b0019c00250001c00070001c004300c74003b0013c000d0001c00070029c001d002d400110004400070004c01b70020c000b00034006b0001c001d01f84001f0013c09850001c00070002c0011000f4000d0025400130001c004900034003d00124000b0001c00070001c00130003400610004400470001c00ad0002c014b0004c008b0007c00070001c000d0000000c701354000b0001c00110005c00670000002650010c0007000340013) (extra := [79589, 79829])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row79589
    · exact row79829
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row84449 : Good 84449 :=
  row_sound (cs := [[521], [37], [37], [521], [37], [281]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row85049 : Good 85049 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row85889 : Good 85889 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_2775 : Span 29 2775 2903 := by
  apply block (n := 128) (bits := 0x124000700074000b00434020b003a4000d0001c0011000ec00650003400b50002c00070040400c70005c00f100034001f0001c0007163e4000b0004400130001c00070013c001d000ac000d034f400610001c007f000f400970000000170001c00070031c005300034000b000a400070001c00430007c00c10003400250037c00070002c000d00044000d0025c00070001c0013007cc009500000000b000940007000340049000ac002b000ac00110001c00070002c00610010c001f0004c00070001c001700000001d00034000b0001c000700044006d001ac5ddd0003400070001c001d0002c00130009400070001c0025002fc004f0005c000d0019400070007c00ad00034002b00074002f0001c00070004c01a50002c001f0038c0007) (extra := [84449, 85049, 85889])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row84449
    · exact row85049
    · exact row85889
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row87629 : Good 87629 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row88799 : Good 88799 :=
  row_sound (cs := [[61], [61], [181], [61], [181], [61]]) (by decide) (by decide +kernel)

theorem blk29_2903 : Span 29 2903 3031 := by
  apply block (n := 128) (bits := 0x13c00110016400070011c000d0f90400530005c00070001c0007000a400250007400ad0025c0007000340011000ec000b0004c00070001c001f0003400e3005d401510031400070002c000d0019c00110003400070001c0007000d4001300034000b000340007002540025001b4000d0009400070001c00290002c00490007c000d0001c00070004c008b00034010d35a74000b0001c00070019c0011000340000000740007000ac00470002c00170003400130001c0007000a4000d0034c02830004400070001c009d0014c00590034c00350001c00070003402950002c004f0005c00070001c001100454003d000bc00070001c000b0000000fb0010c001d0001c00070027400130007c00110002c00070001c001700094004900584000d) (extra := [87629, 88799])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row87629
    · exact row88799
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row93089 : Good 93089 :=
  row_sound (cs := [[193], [193], [193], [193], [89], [193]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row94109 : Good 94109 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row94559 : Good 94559 :=
  row_sound (cs := [[73], [37], [29], [73], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_3031 : Span 29 3031 3159 := by
  apply block (n := 128) (bits := 0x18400d3001c4000d0001c00070002c00000003400350004400070001c000701a8c010100034000b0001c00070001c00170000000e50003400950001c00110002c000d00094006b0001c0007003c42d490004c004900304000b0001c005900034003d000440011000bc00070001c004f0002c00610014c00070001c000d00000003d000a400710007c0007000d400830009400650003400170001c000700094001f0002c002b0004c00070001c001100044000d0007c000d0001c000b00074013900034009d002d400070005c001f0003400130002c00110001c00610039400290028c00c700494000700094000b0010c000d0013c00070001c003d0004400170029c00350002c00070001c01390003400970007c00070001c000700094000b) (extra := [93089, 94109, 94559])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row93089
    · exact row94109
    · exact row94559
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row95339 : Good 95339 :=
  row_sound (cs := [[241], [241], [1429], [241], [89], [241]]) (by decide) (by decide +kernel)

theorem blk29_3159 : Span 29 3159 3287 := by
  apply block (n := 128) (bits := 0x1c000d0002c00c70025410250001c00070001c001d0009400170004c000b0001c00670012401070046400110001c0007000a401510002c000d001fc000d0001c002b0031c001300034001f0005c000700044001100074008b0003400070001c01330043c000d0002c00250001c00070004c00c1001ac000d001fc00070001c000b0027400b30020c000d0001c00070007c00a300034001d0002c00130001c0007000ac002b001c400a70001c00070001c000b0005c00250018401150001c0007001b400110004c00c50002c000700034013300034001f0007400530001c003b0010c000b002d400170004400070001c0013000740000002fc00070001c0007000ac002b003ec003d0003400070001c001100044000b00094001d0001c002f) (extra := [95339])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row95339
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row101429 : Good 101429 :=
  row_sound (cs := [[41], [41], [229], [41], [229], [41]]) (by decide) (by decide +kernel)

theorem blk29_3287 : Span 29 3287 3415 := by
  apply block (n := 128) (bits := 0xd400170001c00070003400250007c0013002cc00070001c00110003401610040400070001c00070019400f10002c001d0001c00070005c000d0004c002500044009d0001c000b001c400470000056d50029c000700034006d0019c007f0002c00070001c00110034c00170007c00f1000740007003a4000b0022c003d0003400830001c00530072400ef0004400430002c00070001c002f0007c000d0005c002b0001c006b00124000b00544000d0001c00070001c0ef9000340013000f4011b0001c00070007c007100034001d0001c00070010c008900044000b0025c001f0001c00250004c000d0011c006d000d400070002c00290007c000d0004400110001c000700034006d00034000b0001c00070037c003d0003400e5001240007) (extra := [101429])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row101429
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row105899 : Good 105899 :=
  row_sound (cs := [[73], [37], [37], [73], [37], [73]]) (by decide) (by decide +kernel)

theorem blk29_3415 : Span 29 3415 3543 := by
  apply block (n := 128) (bits := 0x274003b0004c00110001c000b005d40025002b41f390003400070001c00000005c006d0002c008b0001c0047000440013000d4000d0039400070001c000b00034010f0007c00070001c001d00034045d0003400110002c00070004c001f001fc008b0009400650001c0007001c4000b00074000d0001c000700044001100124000d0013c00130001c00070003400ad016cc00670001c0007000f40059000ac000b0007c00290001c000d000d4000d0004c01150001c00070002c00170009400e30022400c70001c00070011c001d0007c000b001ac00070001c00130025c006700634000d0001c001f0002c00110005c03e50001c0007002d40095000ac002b00034000b0001c004f00094003b0007400fb000440007001b4000d0002c000d) (extra := [105899])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row105899
  · decide +kernel

theorem blk29_3543 : Span 29 3543 3671 := by
  apply block (n := 128) (bits := 0x1c000b00184000d0005c00470001c00070003406550052c003b0002c00070007c00430004c0049002d400590001c000d001b4000b00094001f000ac000700494001100044016f0022c00070001c0013005ec002900124000d0001c00070001c007f000d4000b00044000d0001c00c10005c00830025c01370004c00070002c00b50046c00490003400250001c0011003c4000d0014c000b0001c0007000ec00f100194000d0007400e90001c00890002c00c500044000d0010c00070001c00b300034004f000bc000b0001c00d30004c03370003400250005c000700094000d0002c0025019fc001d0001c0007012c4001f00164021d004f4000700034002b00044006b2f07400070001c0017004cc01190002c00a30018400070001c001f) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row112199 : Good 112199 :=
  row_sound (cs := [[241], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row113039 : Good 113039 :=
  row_sound (cs := [[41], [41], [29], [41], [73], [29]]) (by decide) (by decide +kernel)

theorem blk29_3671 : Span 29 3671 3799 := by
  apply block (n := 128) (bits := 0x1c00070001c01070004402410003400070001c00430031400130019c00350043c00070001c00170007c000b0012400110001c000700434002b000ac000d0007400070002c0000000340061002cc00070001c00070004400110005c000b000a40007001fc000d0019c000d0020c00130001c00e50002c006d00dcc00110001c00070003400000037ce2750011c000b0001c0007000d4002b0004c00950001c000700044003d0002c002f0010c00070001c00070007c00250003400290003400070005c00130028c00110012400ad0001c004900d6c000d0002c000d0001c00070001c031300034001d0018400070001c000b0022c001700034001f0001c00070038c001d004e400c70002c00350001c0007000bc000d000a40013003ec0007) (extra := [112199, 113039])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row112199
    · exact row113039
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row114089 : Good 114089 :=
  row_sound (cs := [[101], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row114269 : Good 114269 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row117209 : Good 117209 :=
  row_sound (cs := [[61], [61], [421], [61], [397], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row117779 : Good 117779 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_3799 : Span 29 3799 3927 := by
  apply block (n := 128) (bits := 0x3a400000012400070002c00490004c00170016400070001c001d0040400110079c000b0001c00070001c01330000000250007c00070001c00130002c004f0003401510003400070001c001f0010c0035001c4000b0001c000700074000d0007c000d0004c0007002b400110002c013d001ac00070001c001700034002500034001d0009400070001c000d000bc00130004400070001c002b000ac000d0002c0067001b400070001c00490005c000d0012400f10001c000b00034017b0007c00c5000f40007000a40061000ec42550002c00070001c000d0046400590004400170001c00070001c000b0007c4d810013c00070001c002f000ac002b00304000d0002c00070001c00250000000470004c000d0001c008b00000000b00194001d) (extra := [114089, 114269, 117209, 117779])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row114089
    · exact row114269
    · exact row117209
    · exact row117779
  · decide +kernel

theorem blk29_3927 : Span 29 3927 4055 := by
  apply block (n := 128) (bits := 0x2c00130003400e5000d400070001c000d0029c003d00034000b0001c000700274000d00094004f0028c00070004c00110002c001d000ac00070001c00950003400c700034003d0001c00070011c005300034001f0009400110001c000d0020c00170002c00d3001fc00070001c002f0022400710007400d30001c000b00044001f0004c01390001c00070019c00a30010c002b0002c000d0001c00c5000f4006b0003400110001c00070013c000b0039400b500034001d0001c000704db4000d0022c01b10002c000700044006d000f4000d0052c00070001c000700034000b000ec000d0001c00070001c00470003400110007c002b0001c00b30005c03c7002fc00130001c00070014c000d00184000b0007400070001c0007004dc000d) (extra := [])
  · simp
  · decide +kernel

theorem blk29_4055 : Span 29 4055 4183 := by
  apply block (n := 128) (bits := 0x1c006d00034020b0046c000d000740007003ec00710005c010100274000d0001c0013000a403550002c001f0011c0007000ac002b0004c00350003400070001c000b0007c00110004400170004c0007000bc003d392d4000d0002c00890001c00070038c06bb0013c007f0004400070001c000b0003400130018400250001c00290010c003d002cc001f0002c000700074000d001c4006d004cc00070001c01190004c000b002b4008b0001c00070003400170014c001f00044002f0001c00070016400670025c00250001c00070007c001d003c4000b0003400070001c001100044008b0005c001f0003400070002c002b000ac000d0004c00970001c000700094004900044000b0001c00070001c00e900074001f0041c00170001c010f) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row125789 : Good 125789 :=
  row_sound (cs := [[61], [61], [110557, 7], [61], [353], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row128519 : Good 128519 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk29_4183 : Span 29 4183 4311 := by
  apply block (n := 128) (bits := 0x5c00ef0001c000b000f400650004400110001c00070004c000d002d400610002c00070001c000700074014b001b400290001c000700034000b000340000005d400130001c00070022400290007c00250002c00070001c000d0004400110014c003d0001c00070005c000b0004c00350003400070010c40250007c000d0004400110001c00c700184003b000a4000d000ac00070056c001300034000b000bc01370001c00070004400250003400470001c00070002c0071004940043002b400610001c00070025c000d0022c000b0005c000700124004f0007c00a70034c00070001c00350002c0029000f400130019400070004400250030400a30019c000b0001c000d004f4002f000000043000ec00070001c000d0002c00110037c001f) (extra := [125789, 128519])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row125789
    · exact row128519
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row129749 : Good 129749 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row133109 : Good 133109 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_4311 : Span 29 4311 4439 := by
  apply block (n := 128) (bits := 0x124001d0000000490001c001300124001f0079c000d0002c0007000ec00170003400110004400350001c0061000ac000b0003400890004c0007000a4006b00b141a2d0007400df0001c00830019c000d0005c000d0007c00070001c01c1000f4000b0018400c10001c00070003400110058405a70009400070002c002500034002f0029c00170001c000d0004c002b000ac000b0004400070001c001f000d4003b0003400e30001c00590002c004300904008b0001c00070005c001100274004f00094000b0001c00250069400610003407c90001c0007001c402f50002c00110003400b50001c0007000bc0017000ac002b000a40007000f4009d0043c000d0000000070001c00110003400130002c000d0001c00070001c00df000340115) (extra := [129749, 133109])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row129749
    · exact row133109
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row134669 : Good 134669 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_4439 : Span 29 4439 4567 := by
  apply block (n := 128) (bits := 0x4c003d0003400170010c00070001c000d00044004300094001f0001c000700224000d004dc000b003bc00130001c0007000ec00110004400590005c00070002c00250020c002900094000d0001c004f001fc00490004c000b0010c0007000740029000bc01250003400070001c00170002c000d007cc00bf0001c00070001c001300044000d000a4000b0001c000700034009700094000d0022c00070001c001d0002c001f0103c00110001c000700000004900034003b0027400070001c000d002cc00b50007400070001c002f00044000d0002c00130001c000700034012500074006d0022400070001c000b0009400430004400110001c00070001c00290004c001f0002c00070001c00070011c002500184003d00034000700044000b) (extra := [134669])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row134669
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row138239 : Good 138239 :=
  row_sound (cs := [[421], [73], [73], [421], [73], [421]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row138389 : Good 138389 :=
  row_sound (cs := [[109], [73], [73], [109], [73], [109]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row139439 : Good 139439 :=
  row_sound (cs := [[37], [37], [37], [37], [37], [37]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row139709 : Good 139709 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_4567 : Span 29 4567 4695 := by
  apply block (n := 128) (bits := 0xf400070002c00430007c000d0028c00070001c010100034005300094000b0004c000700044002b0003400970003401190001c00070002c001d0003400830001c000700574000d000ec00110010c000b0001c000700000001700124014b0001c00070003400c70002c0000000a400250001c007f0004c009d00074000d0001c00070001c000d0034c002b0005c00070001c00070007c00110002c006b0003400070052c013909104000d20564001f0001c000b00274006100000000d0004400070009400000003400250002c003b0001c00070014c001d00034010f0001c00070001c000b0038c015b000ac00070001c00070005c000d0041c000d0002c0007000d4003d00124000d0004400070001c000700034000b003c4002f001c40007) (extra := [138239, 138389, 139439, 139709])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row138239
    · exact row138389
    · exact row139439
    · exact row139709
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row143249 : Good 143249 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row143609 : Good 143609 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row143699 : Good 143699 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

theorem blk29_4695 : Span 29 4695 4823 := by
  apply block (n := 128) (bits := 0xa400c70001c00070001c00e50005c001100044000b0001c00f100194003d001640061000340007000bc001f0002c00470012400070001c001100094000d0004c000d000d400070001c00000003400ef00000001d0001c00070018400290002c00c1004cc00070022c00130000000c50007c00070001c000b0013c000d0014c04b10001c0007000ac0175003a4000d0002c002f0001c003d0003400250007c03350001c00070001c000b0004400ad0046c00070001c000d000a40035002d400130002c00070001c000d001ac04810011c00110001c001d001b4000b0005c000d0001c00070001c00250004c000d00094000d0001c00670004400110007c00650001c00070001c013d002fc000b0003400170001c001300074000d0010c0011) (extra := [143249, 143609, 143699])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row143249
    · exact row143609
    · exact row143699
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row144899 : Good 144899 :=
  row_sound (cs := [[41], [41], [29], [41], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row145799 : Good 145799 :=
  row_sound (cs := [[241], [37], [37], [241], [37], [241]]) (by decide) (by decide +kernel)

theorem blk29_4823 : Span 29 4823 4951 := by
  apply block (n := 128) (bits := 0x44000d00544001f0004c0007001b400470040400250262400070001c000700034002b0002c00110014c00070007400830010c00130013c00070001c000b0052c0095506b40067002b4000700044008b00224001d0002c00650001c00070004c00710013c000d0009400070001c000b000440011000bc000d0001c00bf0030405ad00394002b0002c00070001d09790079c00170003400070001c00a7002d4000b001b4003d0001c00070001c004900074000d0004c00070001c00250003400110009400290005c00070001c000000034000b0003400070001c00df0009400130043400530004400070002c000d000d4001d00bd400070001c0017002cc000d03c34000b0007c0007000340011000940000004f400070001c00070002c001f) (extra := [144899, 145799])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row144899
    · exact row145799
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row149939 : Good 149939 :=
  row_sound (cs := [[41], [37], [37], [41], [37], [41]]) (by decide) (by decide +kernel)

theorem blk29_4951 : Span 29 4951 5079 := by
  apply block (n := 128) (bits := 0x1c000b0037c001d0003400610001c0007002540011000a4003d0002c017b0001c002b0010c00b50004c00a30001c00070034c000b0022c000d00044001f0001c00070029c00c70005c000d0002c00070001c001300034002f001fc01670001c001100044000b00034001f0001c00070001c000d003bc004f001fc00170001c00070007c004900044001d000ec000700034015d00194000b001b400070001c000700034004f000d400130001c00070002c003d0073c00000003400430001c00e9000bd823900034000b000340007000a4004f00044000d0027400070001c00070002c0017000ac000d0001c000700304001d00314001f00044000b0001c00130010c0089000345d310001c00070007c003b0002c009d0005c014b0001c0035) (extra := [149939])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row149939
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row152519 : Good 152519 :=
  row_sound (cs := [[193], [37], [29], [193], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row155219 : Good 155219 :=
  row_sound (cs := [[61], [61], [29], [61], [313], [29]]) (by decide) (by decide +kernel)

theorem blk29_5079 : Span 29 5079 5207 := by
  apply block (n := 128) (bits := 0x7c00110001c00070004c000d0009401010002c00070003400610019c0013000ac001d0001c000700044000b0007c000d0005c0007000f40053000bc001d003ec00a30001c001f0004c0000004dc00110003400070001c00c500094000b0016400250001c0017001ac0067012f4000d0011c00070002c001100034007f000a4002b0001c000700034013d00034000b0045400070001c010f0005c00110004c00070001c001d0002c000d0054400430025c00070009400670007c000d55db4000b0001c010d0003400130003400170001c00070027400250002c00291722401250001c000d0007400110007c02ef0022400070004c000d001b400490058400070001c00ad00cac00250002c000d0004400070013c00000007c07270022c000d) (extra := [152519, 155219])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row152519
    · exact row155219
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row157559 : Good 157559 :=
  row_sound (cs := [[349], [37], [29], [349], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row157769 : Good 157769 :=
  row_sound (cs := [[61], [61], [701], [61], [1801], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row159839 : Good 159839 :=
  row_sound (cs := [[41], [41], [113], [41], [89], [41]]) (by decide) (by decide +kernel)

theorem blk29_5207 : Span 29 5207 5335 := by
  apply block (n := 128) (bits := 0x3400250022c00670001c00070003400000003402c50004400070005c002b000ac000b0003400070001c0065000a4000d0057400250046c00070002c00110022c000d000f400070001c00070003400170011c000b0001c00070001c00f10018400110004400070001c000d0002c015b0052c023b0001c00070001c00970007400bf0005c000b0001c001100034006d000d400130007c00070001c00ef0002c00430013c000d0001c000700000001f0004400110001c0007000ec00000004c001d0003401390001c0151000a4003d0002c00130001c000700124001f000ac000d0009400070001c000b0005c23f90019c002f003a400070001c03370003400110002c00950001c0007000d400a70019405650004c00070001c000b000740017) (extra := [157559, 157769, 159839])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row157559
    · exact row157769
    · exact row159839
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row160079 : Good 160079 :=
  row_sound (cs := [[701], [37], [37], [701], [37], [701]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row162749 : Good 162749 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_5335 : Span 29 5335 5463 := by
  apply block (n := 128) (bits := 0x2c000d0004400130061400490001c00070007c008300074000b000ac00070001c0161001b400c7005ec000d0001c00070002c010f0003400170001c00070019c003d00034005900034000b0001c000700044000d00000001d0009400070001c01150002c000d00194002f0001c000700034001d0043c00110001c00070001c007f00034001f0004c00070001c0007008b400430002c06bb00074000700044000d05fa400610043400070001c000b0012400130029c001f001b4000700034001d0003400110002c01070001c0007000ec00470005c01990001c00070004c000b00574001f0003400710001c0007002d4002900034001d0002c000700394006500094005300b7400130001c000700164000b0028c000d0001c0007000740000) (extra := [160079, 162749])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row160079
    · exact row162749
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row165479 : Good 165479 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_5463 : Span 29 5463 5591 := by
  apply block (n := 128) (bits := 0x1c0007001ac00350003400710020c000b0001c0097000ac00110007c01390001c00070001c000d0002c00670009400070001c000704d24000d003c400130004400070003422ed0013c025f000bc00070001c00070005c00c10002c00a7000f400070001c00110004401390003400070001c000b0013c0067000ac0013000340007001fc00430012400170002c017f0001c00070046c000d0037c000d0016400070001c000b0004c00000090400530001c001100074002f0003401750002c0007003bc00a300634006d0038c00070001c001300094000b00044002b0001c00070001c006d000ec003d00184001f0001c001700034001d000f4004f0004c00070001c061100034000b001c4008b0001c000d002fc015100644001f0010c0007) (extra := [165479])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row165479
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row168869 : Good 168869 :=
  row_sound (cs := [[61], [61], [29], [61], [61], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row171539 : Good 171539 :=
  row_sound (cs := [[41], [41], [229], [41], [89], [41]]) (by decide) (by decide +kernel)

theorem blk29_5591 : Span 29 5591 5719 := by
  apply block (n := 128) (bits := 0x9400000003400070001c0017005bc015d0043c00070001c006d0004c00610002c000d0007c00070001c013300044002f00454006b0001c000b003a4001f0003400d30001c00070001c000d0007400290002c00110001c005300094000d00124000d0001c00070001c000b000f4000d0004c00170001c002b00034003d0046c015d0002c00070001c010d00034001d0039400470001c000d000bc000b0022400110001c00070005c000d000a400250007c00070001c004f0041c02390010c000d0056c000700044001f00000000b00074000d0001c0007000ac001700034040f0019400070002c014b0003400110003400130001c001f001840025000ec000b002d400070001c002900124000d0005c001d0001c00070002c011b0004c000d) (extra := [168869, 171539])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row168869
    · exact row171539
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row173429 : Good 173429 :=
  row_sound (cs := [[61], [61], [73], [61], [73], [61]]) (by decide) (by decide +kernel)

theorem blk29_5719 : Span 29 5719 5847 := by
  apply block (n := 128) (bits := 0x340053011a400c7000ec00070001c0013000bc002b0002c00070001c000d0009402230010c001d0005c00070007c000b002d4017b0012400070001c0007000340011001b400950002c00070001c007164ed4000d00394000d0001c001700544000b001ac00130004400070001c011900034001f0003400070001c002f003a4000d006c40059001fc00070001c00110004c000b00000013d0001c00610003400f1005d4000d0001c00070002c038b00034009d0004400290001c00130014c015d00034000b0031400070001c000d00074001f00094002b0001c00110002c000d000d400df0004c000700034045d002740971000f4000b0001c000700034001f00044003d0001c00070001c00e30002c0013000a400070001c0007002740065) (extra := [173429])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row173429
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row178559 : Good 178559 :=
  row_sound (cs := [[157], [109], [109], [157], [109], [157]]) (by decide) (by decide +kernel)

theorem blk29_5847 : Span 29 5847 5975 := by
  apply block (n := 128) (bits := 0x1c01150004c00610004400430002c00070005c005900254000d0039400070001c0007000d4000b002b400c50038c00070043c00000003400670003400070001c001d00dc400170003400290009400070001c000d00044000b0004c00430001c00fb0007c00290014c007f0043400070002c002b0022400650005c00110001c0007000740013000f4000b002cc0007005fc006b0007c003d0003400350001c00250002c003b0034c01070003400070004c00490013c000d00124000b0001c00070007c001d010fc000d0001c00070001c002b0002c01a3039d400130001c01990005c01390003403550001c00070004401910009400e50003400070001c0007000f4000d0002c001f0001c00070001c003d000d40011002fc00070001c000b) (extra := [178559])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row178559
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row179969 : Good 179969 :=
  row_sound (cs := [[41], [41], [73], [41], [73], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row180779 : Good 180779 :=
  row_sound (cs := [[181], [181], [421], [101], [89], [181]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row181439 : Good 181439 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_5975 : Span 29 5975 6103 := by
  apply block (n := 128) (bits := 0x7400070001c000700034003d004f4002b0014c00070001c00b300074000b0009400070001c00070229403a90003400170003400070002c006d00b14000d0007c002f0001c000700cf400c700184000b0001c0007000d4001f00034001d0057400890001c00070002c001100034002b000a400070029c000d0004c000000034000b0001c001f0031c000d001fc02a1000440007000f400170002c000d0007400070001c001300034008b000bc00000001c000700194001100034003b0019c00070001c000d00094000d0002c00290004c00070011c000d004cc00b500044001d0001c000b0010c002500000000d0001c00070001c25190028c00130002c000d0001c0011004940751000340067003bc00070001c000b00034002500034003d) (extra := [179969, 180779, 181439])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row179969
    · exact row180779
    · exact row181439
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row184649 : Good 184649 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

theorem blk29_6103 : Span 29 6103 6231 := by
  apply block (n := 128) (bits := 0x1ac001f0003401010001c0011000ac000d009dc000b0001c00070001c00a7000a4000d000bc00070001c009d0002c001f0004400110007400070001c0139005ec00430004c000b0001c000d0005c010d0043c01c10001c00070013c000d0002c0049004e400970001c0007003ec0013000ac018d0001c00070001c002900044001727304000d0001c000700b74001f0002c00610001c00070004c04d500a0c011b0003400110001c000b00000016100314003d0005c00070007400b5000a4000d0002c00130001c000700044002b000ac003b0007c0007000a4000b00034004f0030400ad0001c00170043400250004c00110002c0007000bc000d000d400350007c00070001c009500394000b0028c02b30020c00070003400130005c0043) (extra := [184649])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row184649
  · decide +kernel

theorem blk29_6231 : Span 29 6231 6359 := by
  apply block (n := 128) (bits := 0x1c001700bd4002f000ac000b0001c001d0009400c50013c00250001c00070004400530002c003d0003400290001c006b0025c00430005c00130001c00070001c0035002d4000d0056c00650001c00c10007400590002c000d0028c00070001c01a50003401330003400170001c000b000bc0025006bc008b0001c0007002b4000d0069400430002c00070001c0013001fc00110011c001f0001c000700034000b0003400130066400070001c0007000f4012501d2c014b0002c00070001c0025011a4001f002cc004f0001c002b00394000b0007400710003400070007c00110019c001300544003b0001c0175001b4000d00454000d0001c00070001c00c100034000b0004400c70001c00830004c004300034001d0001c00070002c000d) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row191699 : Good 191699 :=
  row_sound (cs := [[61], [37], [37], [61], [37], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row192539 : Good 192539 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row193649 : Good 193649 :=
  row_sound (cs := [[61], [61], [409], [61], [409], [61]]) (by decide) (by decide +kernel)

theorem blk29_6359 : Span 29 6359 6487 := by
  apply block (n := 128) (bits := 0x1c000700404000d000ac00a30004400490001c001f0012400ad0002c01670005c000700034004300034001d0004c00070001c000b000a40025003bc015d0009400070018400250000001a50002c00070001c001732cd400130004400110003400070046c000b0031c002b0007400070001c00350011c00fb000ec000d0002c00070004c004f0005c01070009400bf0001c002500394000b000340000004dc00070037c013d0004400950016400130001c000700124000d0007c0017000bc00070001c002500a0c000b000ac00110001c01b10003400e90004c00000001c00070002c00490007c0199000d400070001c000d00044000d001c4000b0001c00070001c00130020c04d50027400070001c00070002c00470004400110001c0007) (extra := [191699, 192539, 193649])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row191699
    · exact row192539
    · exact row193649
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row197609 : Good 197609 :=
  row_sound (cs := [[37], [37], [29], [37], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_6487 : Span 29 6487 6615 := by
  apply block (n := 128) (bits := 0x2fc000d0007400070005c003b0052c00890002c00070001c0043001c4001f0003400110001c00070001c000b000d401510014c00070001c000700164000d0000000290002c000700044017b0004c006d000f400070001c000700034000b00494001d0007c0007000ac00670003400110005c00070001c000d00254001f0082c008b0001c000700074006100124000b000ec00070001c0007003140071000a4002f0004c00070002c001f0030402c50010c000d0001c00d300094001100034000b0001c00070001c001d000f400130003400070001c00070002c000d0030400110004400070001c011b0025c000d0007c000b0001c00470004c0029000f400830001c0007003c400110002c00170043c00070001c003b05e340071000d40097) (extra := [197609])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row197609
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row198839 : Good 198839 :=
  row_sound (cs := [[61], [61], [29], [61], [61], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row198929 : Good 198929 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row200159 : Good 200159 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row200789 : Good 200789 :=
  row_sound (cs := [[61], [61], [2053, 13], [61], [89], [61]]) (by decide) (by decide +kernel)

theorem blk29_6615 : Span 29 6615 6743 := by
  apply block (n := 128) (bits := 0x28f40101000ac00f10002c00070001c001100044010d0004c002f0001c006500074000b13ba400170039400070022c01a500094000d00044000d0001c00710007c001300034001d0001c0007000a4003d0010c000b0003400070001c0011000d4001d00124002b0001c00070002c019900000000d002d400070001c000700034001300044000b002740007000940017000340059005fc00130001c015b0002c0000000740191000ec00070001c000d0013c001f0097c000b0001c0007001ac000d0004c002b000ac00070003400b50002c00e5002b400350001c00070028c002500ea4001d0046400070025c00130019c00e30003400110001c000700000001d0002c0000000340007003a400b500124000d004cc00070001c000b000440097) (extra := [198839, 198929, 200159, 200789])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact row198839
    · exact row198929
    · exact row200159
    · exact row200789
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row202679 : Good 202679 :=
  row_sound (cs := [[61], [61], [29], [61], [15877, 17], [29]]) (by decide) (by decide +kernel)

theorem blk29_6743 : Span 29 6743 6871 := by
  apply block (n := 128) (bits := 0x1c002b00034a7b90027400130001c00070038c008b00034000b0025400e90001c005900044027700034003d0001c00070002c000d0004c003b0007400070001c00530005c009d0031c000b006ec000700034060d0059c002900194003d0001c00130002c002f0030403c70013c00070004400610007c001700034000b0001c016f004e400c700034006d000340007000d400bf0002c0011001fc00070001c00070007c006d01d5c000d0005c00070001c0025000a4001300094001f0001c0007000ac002b0002c05170001c0007000bc000d0007c003d0003400670001c000b0004c000d000f4001f0016400070001c00830028c000d0002c00070001c001d0003400000009400350004400070001c000b0005c0061003c401b70001c000d) (extra := [202679])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row202679
  · decide +kernel

theorem blk29_6871 : Span 29 6871 6999 := by
  apply block (n := 128) (bits := 0x4c00070001c0029002b4001f00034000b0003400070001c0049002cc000d0007c00070001c00070002c00130005c000d0009400070001c001100034033d0028c000b0001c0007000bc003500034003b0001c00070004c000d0002c00110004400170001c00e5012a4000d003c4006d0001c00070001c006700164000d0007c00130001c00110003401910002c00fb0001c00070005c001d00544007f0720401330001c000b0014c000d0004401190001c00070001c004900184007f0002c00290001c001f0019c00170052c000d001b40007000ec000b00074004f0007c000d0001c000700c0400610020c01750002c0007000f4046300044008b0003400a70001c000701b64000b0007c03d10001c00070019c017b00694000d000a40011) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row211319 : Good 211319 :=
  row_sound (cs := [[41], [41], [109], [41], [109], [41]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row211889 : Good 211889 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_6999 : Span 29 6999 7127 := by
  apply block (n := 128) (bits := 0x44013900094000b0001c00070003400b5000a4001f0005c00070001c01c90002c00710018400110001c000d000a4001d0049400430066400070001c000d00454001f0003400c10001c00130004400970002c00e30001c0007001ac002b000ac00df0019c000d0001c000b0025400290007400110004c00070010c00350005c022d0002c00070001c00070031c0049000000859000bc000700044000b001fc000d001c400070001c00070009400ad0019c00170002c00070001c0000000340011000ac00070001c00c70004c000b0003400590019400070001c000d00394000d0022c00830001c0007000ec000d0056c003d00074000700034006d00614000b000f400070001c00070046c00110004400430007c00070002c00170022c0175) (extra := [211319, 211889])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row211319
    · exact row211889
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row213989 : Good 213989 :=
  row_sound (cs := [[541], [37], [29], [541], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_7127 : Span 29 7127 7255 := by
  apply block (n := 128) (bits := 0x5c00290007c00a30003400070001c000700b1400110002c00890025c00070001c014b00094000d0031c00250001c000b001840017000d4000d0004400070004c03970003400710002c001d0001c00a700c74004f0003400470041c000700584000b0007c00490005c00130001c000700074000d00464002f0002c000700034004f00034003d00044006b0001c01670007c000b0004c00bf003ec0007006dc007f003940061005bc00070001c00110004400430034c0053000340007000ac0013006bc000b0034c00b30001c001d0005c002500044000d0049400070002c0089000bc009d0054400070001c00070007c002900034000b0011c000700694000d000ec00170013c00c50001c00610002c000d0000000130001c00070007c002b) (extra := [213989])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row213989
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row217829 : Good 217829 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row218819 : Good 218819 :=
  row_sound (cs := [[41], [41], [29], [41], [73], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row220529 : Good 220529 :=
  row_sound (cs := [[181], [181], [337], [101], [397], [181]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row220559 : Good 220559 :=
  row_sound (cs := [[41], [37], [29], [41], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row221399 : Good 221399 :=
  row_sound (cs := [[61], [61], [113], [61], [6301, 23], [61]]) (by decide) (by decide +kernel)

theorem blk29_7255 : Span 29 7255 7383 := by
  apply block (n := 128) (bits := 0x1c00070003400000004c00d30002c004f0001c0007005d4003d0063400170001c000700074000b0004400110003400070001c00130045400470007c00490002c00070001c00000000001370087400110001c001f002cc000b000ac000d0004c00070001c001d000d400650031400070001c00070004400610003401f30001c00070001c00170019c000b0003400070001c003b0038c000d0007c00110001c00070002c002500074010f0037c00950001c000700034014b0005c000b0001c000700044002f00034000000224011b0001c000d0002c00830011c00490001c0007000a4000d001c400110022c000b0001c0007010b4004300094010d0052c00070001c01510002c00970004c000d0001c00070000001b1000ec002b000ac0007) (extra := [217829, 218819, 220529, 220559, 221399])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact row217829
    · exact row218819
    · exact row220529
    · exact row220559
    · exact row221399
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row224729 : Good 224729 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_7383 : Span 29 7383 7511 := by
  apply block (n := 128) (bits := 0x3400250002c0007001c400530012400650003400490001c004700124000b000d400350009400070004c002500000000d0109c00290001c00070003400110007400c10001c000700164010700034000b0010c00130001c000d000ac001f00394009d0004400070002c000d003c400170009400a30001c00250057400f10004c000b0001c00070001c001100044000d000a4000d0001c00070002c001d00034003d0005c0007000bc00130013c001100034000b0001c0089000ac000d0018400490007400070014c01390002c000d0020c008b0001c0011002d402590063400e50001c00070001c001f0003400290003401850001c00070037c00110002c00130001c00070001c000d0005c0067000d4002f0001c000b0029c002b000ac0025) (extra := [224729])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row224729
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row225809 : Good 225809 :=
  row_sound (cs := [[12841, 6421, 13], [37], [29], [101], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row228869 : Good 228869 :=
  row_sound (cs := [[16069, 5], [37], [37], [101], [37], [449]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row228929 : Good 228929 :=
  row_sound (cs := [[4591, 7], [4591, 7], [29], [101], [89], [29]]) (by decide) (by decide +kernel)

theorem blk29_7511 : Span 29 7511 7639 := by
  apply block (n := 128) (bits := 0x19400110004401150031c00070001c006700000000b00000000d0001c00130007c01b70005c006b0018400070002c04bd009dc003d0003400070001c0007000a4000d0010c000b0004c000700544009500044000d000ac00170001c00670002c00b505bb4001f0001c00070001c0455000340013012f4000b0001c00070007c001d0074c03a90043c00070005c000d0002c001f0010c00070001c001d000440059002240161001fc000700034003d001b400c1000ac002b0001c01a30003400170002c00110059c0007000d4016f0144402dd0025c00e30001c000b00074003d01b7c006500034000700044004f006dc001f0002c00df0001c000700000000d4b364000d0001c00070001c000b0003400110004400070001c00ad004040013) (extra := [225809, 228869, 228929])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row225809
    · exact row228869
    · exact row228929
  · decide +kernel

theorem blk29_7639 : Span 29 7639 7767 := by
  apply block (n := 128) (bits := 0x1c002f0046400610073c000b0005c00070004c000d0009400110014c00250001c01390002c000d0007d14c10001c000700034001d0010c00490041c000b0001c001700034006d0019c0029001c40007000ec002b0002c06790003400070001c0007006ec00110004c00250003400070009400e50005c000d0011c00070001c0007000d400350002c000d000440007002cc00130019c0049004e400070001c000b0003406850003400170001c0007003ec00110007c001d0002c003d0001c013d0020c000d007f4007f0001c000700304000b0025c002f00044006d0001c01cd0003403010003400130002c0007004dd465100034002500074001f0001c000d00454000b0012401750001c00070001c00170004c002b0009400470001c0007) (extra := [])
  · simp
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row233489 : Good 233489 :=
  row_sound (cs := [[241], [37], [29], [241], [37], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row233939 : Good 233939 :=
  row_sound (cs := [[27901, 7], [757], [421], [401], [89], [421]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row234599 : Good 234599 :=
  row_sound (cs := [[61], [37], [29], [61], [37], [29]]) (by decide) (by decide +kernel)

theorem blk29_7767 : Span 29 7767 7895 := by
  apply block (n := 128) (bits := 0x3bc000b0001c001100044021d00074000d0001c00070001c001f0002c00b3138d400070001c00070010c001700034003d0004c00070001c00e5000a400c1000d400070001c00070ee04000d0002c001d000ac0007000a4015d0011c00130005c00070001c000b00034001d0025c00710001c00070001c001f0004400610002c00530001c000d0004c00c7001fc01a50007400070001c000b00544017f0009400110001c00070043c0000001fc000d0002c0007001840035000bc00830007c000d0001c000700044000b0003400670001c00070001c00d3000f400000003400070001c004900614000d0009400110001c00070001c00a300074000b00000009d0001c001f001b40013002d4000d000a400070002c002b0003401010004c018d) (extra := [233489, 233939, 234599])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row233489
    · exact row233939
    · exact row234599
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row237689 : Good 237689 :=
  row_sound (cs := [[61], [61], [1549], [61], [397], [61]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row238949 : Good 238949 :=
  row_sound (cs := [[241], [241], [29], [241], [397], [29]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row240059 : Good 240059 :=
  row_sound (cs := [[61], [61], [29], [61], [73], [29]]) (by decide) (by decide +kernel)

theorem blk29_7895 : Span 29 7895 8023 := by
  apply block (n := 128) (bits := 0x3a4001d000a400070001c000d0007c00250002c001700094000700044006700184004f0003400130001c000b0034c0000000bc000d004f400070007c003d0004400110002c000d0001c0007000f4002b0004c001f0069400070001c000b0003400290003400890001c001d0068c008b000d401370002c00070001c0013000ec000d0000000070001c000700034000b001c400b50001c00070001c002f0003400bf0003400070001c000700074007f0005c00430004400070001c000d00094000b0012400070001c00070052c000d001b400130013c00070002c00110003400590000000170001c003500584001d00094000b005bc00070045400610004c016700044003b0001c00070002c001f000ac00250003400070005c002901834000d) (extra := [237689, 238949, 240059])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact row237689
    · exact row238949
    · exact row240059
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row241679 : Good 241679 :=
  row_sound (cs := [[73], [37], [37], [73], [37], [73]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row242789 : Good 242789 :=
  row_sound (cs := [[181], [37], [37], [101], [37], [181]]) (by decide) (by decide +kernel)

theorem blk29_8023 : Span 29 8023 8151 := by
  apply block (n := 128) (bits := 0x1c001d0025c000d0002c00070001c0029002fc002f0046c000d0004c00070001c000b0003400ef0003400350001c00110005c020b0003401b10002c000700314000d000740013005d400070001c000700224000b0004400a3000f400070003445f50013c00170037c00070001c00590004c00b500394017b007040007000bc000d00000000b00034001f0001c0007000940049000ec00250003400070002c00110004400430019400070001c002b001fc0071070f4000b0001c00070001c0089004e403550004c00110001c00170002c02390003400000029c00070001c000d00254002500034000b0001c011900044000d0019400430001c00070001c01250002c000d00094001d0001c000700034002b0003400110040400070004c00e5) (extra := [241679, 242789])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row241679
    · exact row242789
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row245039 : Good 245039 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem row245129 : Good 245129 :=
  row_sound (cs := [[61], [61], [29], [61], [397], [29]]) (by decide) (by decide +kernel)

theorem blk29_8151 : Span 29 8151 8279 := by
  apply block (n := 128) (bits := 0x2c00070001c001f0028c01910003400130001c00070059c000b0005c00110003400070001c003b002b4000d0031c00070001c00e9000a400c10004c000d0001c000700044004300034000b0007c00170001c00070003400b30003400350007400070002c0013000f400110003400070001c0007001b4000d0038c000b0001c00070005c001d1f064000d01b3400670001c001f0002c0043000340047005fc00070001c00ad0020c002b000ac000b0001c000d0037c00110004400130001c00070001c000d0002c0115000bc00070001c00f1000a400350007c01850004400070007400610004c00430005c000d0001c003d0000000530002c0000007ac00070063400110007c004900034002b0001c000b001ac01330057401b70001c0007) (extra := [245039, 245129])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact row245039
    · exact row245129
  · decide +kernel

set_option maxRecDepth 4096 in
theorem row248909 : Good 248909 :=
  row_sound (cs := [[13], [13], [13], [13], [13], [13]]) (by decide) (by decide +kernel)

theorem blk29_8279 : Span 29 8279 8336 := by
  apply block (n := 57) (bits := 0x170001c00070001c002b00494000d0004c00e50001c000700034001d0002c000d000ec00070019c001f00034013d0010c00070001c000b1ec7400130009400290007c000700124000d00f9400490002c00110001c007100000000d00074003d0001c000700034000b000ac002b0007c00070001c010100044016f0011c0059) (extra := [248909])
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl
    · exact row248909
  · decide +kernel

theorem span29 : Span 29 87 8336 :=
  (join (join (join (join (join (join blk29_87 blk29_215) (join blk29_343 blk29_471)) (join (join blk29_599 blk29_727) (join blk29_855 blk29_983))) (join (join (join blk29_1111 blk29_1239) (join blk29_1367 blk29_1495)) (join (join blk29_1623 blk29_1751) (join blk29_1879 blk29_2007)))) (join (join (join (join blk29_2135 blk29_2263) (join blk29_2391 blk29_2519)) (join (join blk29_2647 blk29_2775) (join blk29_2903 blk29_3031))) (join (join (join blk29_3159 blk29_3287) (join blk29_3415 blk29_3543)) (join (join blk29_3671 blk29_3799) (join blk29_3927 blk29_4055))))) (join (join (join (join (join blk29_4183 blk29_4311) (join blk29_4439 blk29_4567)) (join (join blk29_4695 blk29_4823) (join blk29_4951 blk29_5079))) (join (join (join blk29_5207 blk29_5335) (join blk29_5463 blk29_5591)) (join (join blk29_5719 blk29_5847) (join blk29_5975 blk29_6103)))) (join (join (join (join blk29_6231 blk29_6359) (join blk29_6487 blk29_6615)) (join (join blk29_6743 blk29_6871) (join blk29_6999 blk29_7127))) (join (join (join blk29_7255 blk29_7383) (join blk29_7511 blk29_7639)) (join (join blk29_7767 blk29_7895) (join blk29_8023 (join blk29_8151 blk29_8279)))))))

end OMA.Sieve1052

open OMA.Sieve1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R2.H1 := by
  intro z t D hz lo hi ht
  dsimp only
  intro hp _ hw hd hb hf
  have c : Constraints z t D :=
    ⟨hz, hp, hw, fun q hq => (hd q hq).2.2.2, hb, hf⟩
  have neq (q : ℕ) (p : q.Prime) (lt : q < z) : ¬ q ∣ z := by
    intro dv
    rcases hz.eq_one_or_self_of_dvd q dv with e | e
    · exact p.ne_one e
    · omega
  have h2 := neq 2 (by decide) (by omega)
  have h3 := neq 3 (by decide) (by omega)
  have h5 := neq 5 (by decide) (by omega)
  obtain ⟨k, r, hr, he⟩ : ∃ k r : ℕ, r < 30 ∧ z = r+k*30 :=
    ⟨z/30, z%30, Nat.mod_lt _ (by decide), by omega⟩
  subst z
  interval_cases r
  · exact False.elim (h2 (by omega))
  · exact span1 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact False.elim (h3 (by omega))
  · exact False.elim (h2 (by omega))
  · exact False.elim (h5 (by omega))
  · exact False.elim (h2 (by omega))
  · exact span7 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact False.elim (h3 (by omega))
  · exact False.elim (h2 (by omega))
  · exact span11 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact span13 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact False.elim (h3 (by omega))
  · exact False.elim (h2 (by omega))
  · exact span17 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact span19 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact False.elim (h3 (by omega))
  · exact False.elim (h2 (by omega))
  · exact span23 k (by omega) (by omega) t ht D c
  · exact False.elim (h2 (by omega))
  · exact False.elim (h5 (by omega))
  · exact False.elim (h2 (by omega))
  · exact False.elim (h3 (by omega))
  · exact False.elim (h2 (by omega))
  · exact span29 k (by omega) (by omega) t ht D c
