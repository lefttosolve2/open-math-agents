import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1

/-!
Erdős 107, case H3 with g 6 7 8 true and g 7 8 9 false.
Credit: @manolosake for the new branch certificate and replay.
This adapts the certified verifier and chain lemmas from the merged neighboring
proof Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1,
originally from commit 7414cd75797ba9e3ded0e6921083ce214e8ca907.
The split variables are g 8 10 11 and g 11 12 13.

The SAT encoding uses one variable per increasing triple, the no-alternation
condition on every packet, and clauses forbidding monotone chains of lengths
five and six and the two prescribed pairs of chains. The fixed values
are propagated before the individual checks. The new CaDiCaL refutation is
trimmed backwards from the empty clause. Each retained implication is
replayed below by kernel reduction, without trusting the search procedure.
-/

namespace OMA.E107H3R1H4R1H3

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = false ∧ g 6 8 9 = false ∧ g 4 5 6 = true ∧ g 8 10 11 = false ∧ g 11 12 13 = true

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n
(n (l 0x57671e801247956de1a98fcdbe04966f25c96ab06737bd9ebcad5f66e2a5e97bd02737bc129cde9fe73798f9cde63f3af68f9cde5fa72b58fbcde00673798ebcada7f2f798e9cbd004a6f14b596aa3e6b798e9cad9fa62f57e9c8d6bef37a5c978b9725ead7d9c8a 0x82448d65fe9cd97a62f6053124004a7380235bc008e6f18fcead049167a5dc78a00496f27f98de97e737a5e978c9725a2e3b946a97a5ef28e9acd008d67d3b496a4ed65a98f9ecd53165ad5d9c6a67ef37a7f9ade5ff3ab54b576aa3e6f7812459c00737bc012379 0x5fa76294c586b5766de80129cd00496700234899fa63367e98ad004b3bc39cdef93255e27e98bc4ad5ce91635248f251e23b956a5faf2357ebcad008d1e41239bc00566f17fbcde04a73bc02359e048d170012359008d6701245bc16737be9fcade00673bc0129ef 0xd673bc02349f4ed5daa9fbade049167c29cdef8648d1c012459004917013cdef8ee51a13a7846048d6714c597b865491e2c9378056737823459c04b37bd3b594a937166c45cdef05273794b586a8f255e23c978b52d65a049cdef571e1ad5d9c78008e7bc01249c 0x82448de4c578b5fe7a28019def049673609312581448d23c956b8f25eae4c957b5fe73792b673a049673c129bce048d1667f98ce9765e301259ef87249e01259ce004927e0521349315ead0513248f255ed3b456a86548dd4b597a5fa72f65e98cd5f6722c029cde 0x8d33802349e4ed5d2859bcef26b37bd2b574a5766da8259cde04a6f3e295347864c9151735260048ef20921358648d153b784a00f37be3c958b8ee519c0149bc824491c019bcf49cd51a093127004967c0135bc0048e70012489008d164059cde0d166f005cdef 0x9771ead0713240d66f3d3b476a048d73e1942375f672ae4b567a97e5ef25f97ce4ad1ce97e9b8d4a158d13b674a0048f3a3c945808d167d3c486b4ace5a035cdef1167378139cde49d14d95d7b6a8ae51aa1c925704a6f78125cde4a15cd001259e4ad15a80139bc 0x66f795d9c7b08d16790712340496f380123ef004927a3dc4784f161ac02345c0048e252b396a81944900234cd4e15d1a4c978b048de724c97ab67f3ab65ec9bd57671a012479c4a95cd90615348b251e16d7c8a9725e2801239f8ee515d16253400b37bc123cef) (l 0x575f1a94d9b6a824c49001239e0127378029cdf00a77be2c94584ad65a80124bc00497bc0125cf0049734012cde82544913c496b01166f001235f825448e3c947b8f2515e3c95688ed59ea09123486548d17f9ead8ee55a01235bc52d65e22b93574615c9015cdef 0x8fb1674239cde4ad5da9062513004966e5ec7ad815048e09512700966f00123458ee51603457bc4ed65a00235cd008d33d07142304e6f793b586a048e7393b597a53165e117452311673bd7e9bad67b36ae5fc9de049166d9fcdbe8ae4da22b936a97a5eb54c59ab 0x67f3af61dc25987249164c96ab8ae51601259de57a71f4578bde8b2562e1c9258576722c013cef0048d3a2c945b45c94d9174526418d448359cde008de701239ef4e9611a5fcbde8f251ac12349c1166f780149ef57672292b793a8b255e0125cef08d1e723c945b 0xd16738357abc93fa7362c97ab41c8c5023cdef004a73c01245f08d16f025cdef41d14492b496a11677be5cb78a008d2f23c957a4f165ad8e9bad93b26f53b497893f2778123cde87248d44578bc4ede52a5fb9ce9771a298f9ebd4a9e0d94b786a824491478cdef 0x4ed255e09213493e737a0c912582484dc0124cf00497393b49680166f7a3b5479008d66d0615238fa5ef53d9b6a53571e012379b57669e17f9ecd53565aa5e978d8b24d9e1b92478b255ac56cdef531e1ae7ec8ad006737c1278bc97a5af413459c08d1e6c039cde 0x4e9e15a3c96ab048d16e4ec59b93b16757fbcada7eeb399fbcae5fef6ba5c968a63e72b94b59674a514de5fc9bd865491a5f98de8b24d5e2c957b8ae4d9e29534686549201245cd0566f782478bc8b252ad2a78468b251a02349bc00d66f03578bc0048f3c0234ef 0x9fe62f17fde8a8a54d214d597a8244d1c12479b05166f22b946887249ed5d8b6a04a77be2b934a8f2566e3dc59b0d273780139ce0d1e2f0239bde8250494259cef08d6f3e1c235b825449801235e166f7bd3d4c788f15e2c0235ce4615cd1071523008d2fa4e59cd 0x4f165e0249cde08de2f001245e004933a2ec59d08d6f3802345e4ad25a00135ef53571e8059cef8f9673404cdef0d66f78139cef4eda52a3b957a82548dc0234bf86508d62c938b531662d3d7b4a4ede1a812379f00533bd7eac8d97e6f3a4c567b0566f3d5e9d78) (l 0x8ad4de64b957893a5ef4015cde52d5da14c59685fa6a357e9b8a0495ef25cb68a4a960d97ebd8a8ae4d190512348ae55a8029bde4ade12a1923488ae4d212a574645c8d151735240048d3c0123490048d300124ef8f252ac029cef004d1e401359c45c951a3c9468 0xa6f3bc0134590d677be2c95685ba32f53a57468ae55a117253445cd0992c497a825049c259def464951c235cde4ace59d4d9c7a0048d723c478b8f159ed3b47684a0dd1a3dc59a04d66f24fb9ce93a5ef21952368ee55e019bcef04e77be3dc578048d2f17fbead 0x93255ea2c937b9fe6f7a1c94784a920da2c93ab4ad14ea4e59bd9395ef4159def53165e94c586a5b9f2b52d7b3a0066f392b794a1e2b7bc149bde4ad9d281478bc049e3396ebcad4ad58e92857468f256ad07341241cd4480123cd825048e4e98cd08e6f380239cf 0x4b4f1e12c486b0166f3c059bce81948d2095128819448d07452357a75e93b59789315aac58bdef04de2f0357bde8f2522c359bce04d6f3e4eb59c04e6f3c12345f048d27812359e05337be195238048e7341239cf048d66e1b9237048d1e40149ce57af1f65eb9ac 0x49e3356e8cad8ae519d2d7b4a0496f3e2c946b4a8dd1a3b945a4b161ac35bcef870c9e52c396b0d633790523148f1166d4d586b08d67bc239cef63e72f69ecabd414488d2d59489fe63362dc3788ee51e12b586a82508d401279c00493342459bc004d2f002349c 0x48d26d0614234f125ea4c978a8fa5e318fbcad048d1781237bc05277be1b92381166f3a5fe9bc5feb3798f9ead9fe6f38459cdf53671e128473605673bd7ecd8a872496c1259ab53161ed6d7cab53165a8015cef08d1a6c23469c4a15cda1b924853571a97e9c8a 0x4ade0e8129cdf8b715e10712450e6f3be3fe9cd8fa56f67e9abd026f3bc239def41c904d3c4978008d6760c91244ed659d1925374188c5057adef008e7380245bc0d2337a5ec8ad4a965212b476a4ed25613b486a4f571e23c978a4f1662e3c94678f151e5293547 0x87248de4b957a52965a25fc9be97ee6b0049cef93715ed9fbcad93655e24e958d93656322c934593a56f65f96bc86e49162b93454ad18ea0912488ae4d1c1249bc5fefa2a0913458724de02359bc091eaf21b92574ad64e82468bc5b632ad2d573a4b6712a2c947b) (l 0x8d6739062413004916c012def08d73be1c23594f126ad2c397a5356dea5dc78b5fe6f7801459c4f565aa4fcbde08e737e3e96bd4ed65223c568b8ed51e81235ef15f37bc0235be0055ef0345bcf93f26f65ec78d005273e4cb59b8724d6e4c568b932d6694d9c6a 0x870c9663d958c00e73be0c91238fe7378357bce8f715e83578cd8b0d66c3459cf8fb26f63dc4598f715ed1825364b561ad1b2568a7fab355e8cad5bef378239bcf8b24d615d8c7a824851d6f8cde93e5ef049bcef4b531e0248cde08d1738245bde8708d1424cdef 0x8b14de59fbeac97b1ef40159cf1166f3d8facde93256ad5e8c6d8724d6049bdef00917bd5ebcad87251625e97cd051ef7a1c94685fef6292a57488724a6d5d9b78535edaa1c52798b711e15c78ab8b2515d7e9dab095e2f25ec9ad0966f791835264e9e1163b457a 0x5366de8059def418d04a1dc3780d6737d1845264f1262d3d5c6a575f22a4f9bce04d6738139bce8b0d1653d5b674184c900235bf93e56f13a59684e925a13d586b4ad9ce012379e8f655e93d497a4f115e13d5c7a4f1e1ad3d9c6a4615c8e16523404d5ef24dc578 0x8ae515e2e97bd8b24d6e4fc9be93a5e3118572645c8d1a0c91278b24d1d172436008e7353c59684f165ea4f98de08d173c2345cd0915ef10725138b151ee2b547a004926c259bef8b159ee2dc59a0d173798fbead57f3af54d5b6a93f166c0159cd4ad21a8349cef 0x4916761b924a41894d02478ce8770a6e2c947a9765eb22d947a051673a1dc278051673e0913488708a6e5d97ab4a96118246abc04d1e722dc59b8fa5ef23e95bc864c91e1c32458f2d5e8345cef8fa56340123bf0d167bc039def8fa633401239b08d5ef16d7b8a 0x9355e320c9157048deac1234898ad4d1e1c42595feba357fce8d57a75a00145cd63e76fa5f97cd04917396e7c8d5315dad5e7d6a0566f3a1b9367009173d4c698b4ad20ea5e96bc571e1aa1c947b04927352a67485766e2a2c948b8724a2e1b52498b14d1812479e 0x8f966f40159ce63ef6b93d49780d337bc58cdef4b66daa4f5cde4f565e92b374a4ed5d20349bde4acdd215d7c688f251e802369c4e95d221953478acd1e64f59ce05273be1b935a86e48d53b457a4f126293d5b6a4ad5ce01239de4ed25e81235ce9395e31072346) (l 0x4689cda3d947a8ae5168029bcf8f7115d2c456b00967353c456b00492762c435908d673e2c548957f7a28012bce08d166d3d594800496fe2b54798b70d652b39784b0e5ed1b37288f95e313a5947016737c01235d055e2f0023def8f1526e3f59ce0d16f7a095238 0x8d16752b564a535e6295d7c6b0056f3a2b534a004e7be3e9578468dc98013bcf86cc9e61c325b0048ef8358def0d6f7be3fc9de4b0e5a23f49ce8f115ec01234b004d6793b576846d5ce0257bde46ca4e0049bde8f91e322e95bd8f251695d7b6800a6f393d5c68 0x57631aa1b945853561a94c587a41c48da1c945b53631ad2d5c484b5a5217d9a8a049a6f22b54898ad4d241459cd8304a6d2a6738535ee28025cdf531662a1c9248872492a1c527b005737e1c9267091e3361dc47887249e95eac6d87649ea2b94784b67158256abc 0x526f393d7b6a41c8d153a7948535719d7fac8d57669a12d593800933bc0145ce8714de62c93684695c995e9d8c932562e4e98bd115ef780145bc97b1a34045cde46d1ce22c978a005167c015bcf04916fd2a5738531659c145bde051737819bdef93259ee2b937a 0x53561ea3c547b8f15a6c01235b421184a3e57bd08d737d5e9d8a86e4d625ec8bd87108d53d9b784ad5d212b364a8f259ee3c956a4ed59293d5b4a4e95da0023bce8f152ad3d5c6704d1e6e1c937b93966f002345b93ee6b13c497b8b25e2c1359ef93a55f13a5978 0x93655e95e8d7b575f2ac01259d012737e0c945863e72f93d486b0926f791a273408d1e752c49ab4b125e22c578b4b56de0247bde00492fd1925360966f38259bcf08d6f7a0c51264e965200459cd4b0e5e001245d4b521ae5ec78b67f3aad2d486a00d37bd8f9bde 0x830c4943459cd8b0de2e3ec59b57a71ee3b467a8f927355e7c8d8ba5af52c576b04de3391a27468b24de801279e09167bc249cef82484964ec58d93e5f3a4fe9bc93f96722b457a4f1612d3d9c4a004e73c01359f4a9e1162b957a00916721c92474691c9a5f978c 0x4a9e15858adef08d16f8578ade4b5e0da2dc47a8724aae7f9ace4b1e8ed2d783a8ae4d622c9467095e3342578ce46158d11b35288fa5f363d956a4a8dd591837264f6715a1c9234870ca6e3cb59a4a8e5a22b367a0d5e33a3d94580d16f380359ce8fa62f4039bcf) (l 0x86c91e61b53790053378024cde97a5ab55e8d6b4695c924c968b465149e4e567c00567bd2d9c3a83049661b92464a964e21c945715af3be2c936b04917be1b946787251ea1b945a4a91cda1c946b53162ad2a5734009a6ac12bcef4b59ce8025bcf4a9e5200346ab 0x4611cd93c596753572294e7cad86e48d0135cef04d6f394e9c7d04d66ac349bcf83048d506152404d26f20c159b8770d660c123b52965e001bcef93ae6b21b935793d66f0149bcf93a56f23b75684f62d295e9c8d048e26d3d9b7a86508e118562300927382367bc 0x8bb55ed3d574a004afbd3d4c7a008d17c02389c8f9522609513767efab64f59de1166af12c396a8f55e312d397a8ed52263c567a00973793d5c4815ef7bc02379b4b0e62c1359cf86e4de20942371166fbc45bdef4f56de12b39484acd528137bde8724e2d3d7c56 0x9673e1c957883248d64d978c01277bc259cdf82e44965f9bde0126f3d3c597b93b56712b497800937bc2345ef8b952351b27384f125a8234abc8b151e59fcdae4609cda0c2135091ef38245bce00492f8245cde8b711664cb57a08d2f3c012bcf08def7a2ec59b 0x8b2562a4ec7bd008e77a2c96ab4ed61192d5b6a46d1c994e597815e3378257bce57ef6292b584682e44902378ce115e3382459de4b165220c9257115eaf107124683248e13c59ab8b64dea3c946a4f521ea2c939b5be737a2b957857ef3782378cd57af5e82459cd 0x8fa51711835248f65e323d957c83244dc3459be4691c952b356a0d15ead3d9b564a915a12935488f7119c0134cf464d49c013cde0d1e3352d456a8fae6b23cb4598fad6722c345b0048e763dc45b00e6f7839bdef8f926f23f49bc8f916723f4cde5ba72b5063514 0x4b62ce802479e4a958e012489c877096d2d67488714a6e2c54ab4b59d292d784a04d67352d8b4a0919ead4d6c8a4a960d12d57384b5e92e1c945a57a75ed4d59684b66d2a1d927805162f22dc48a8b256ad2a56488b15a2c1347ab08d1ef109124646cdc9a3e956c 0x4a965a15ecd7a4b59ce002459b87109e4457bcf5feb638024bcf937166a2b43795356e2a2b53890051a714e9d7a87709264d957c87649621c924b93159e95e8a6d4a114d94d9c57830492c145bcf4a514e21d945c52d61ea1c948b57631ae2c936a4b15cec1457bc) (l 0x4d9ef21b923683148d847bdef008dead3b584a8f65aad3d786b4f1e2ad184723461188c1234ce048e278123469048d67c1234cd4f56dea1c42394f671ea1c923800527353d7c6a86e48ea1c957b871566c1478ce0516f394a576886d51e64ec57d8b15e281245be 0x831448d2d3c678fd66f001236915e2f3a3c569a4b1a62d2935464ace51e5fc8de57b362a0c123493962f53b45784f52de12b35484eda522091238832451c13459f8724d9d0856234f5e11a1b934a86e4d1c015bde4a925a20b1235011673d2b35684244d161dc59b 0x8b959f11925488b159e91935468708dee2ec57d00496f82359ab464d51c02345d0116f3d3d794a4b565a24d57ab8f95270347bde4acd1aa3ec48d536722918362493b566e4f58ce93d67363c56ab004d17e3f59cd8f552265fd9ce008f37d185624004d16e0c5136 0x8b95e312b497a5356de22d43898b14d252d5c788b1526e4c559b8b11e2e2ed48c15e37bc012cdf004d1720c512483104952d5c674b56d9d3d456a8bb11755fae8d57a6a342459ab57eb2355eac7d93ad5f15fad8e57ab5e001279b8b2d1e91b37488b95ef5085612 0x4b571a0248def57a32f52d5c464f531620c21344b66d162c535915e33bc2459cf83249613d486a008d27402389f04de3363d478c004d37c1245cf4ad15a13b4567004a7792a483508d67352d4c58832516d5d8c7b0049e7e4fd59c8bb123423489c536722c2349ef 0x4ed259d3c49584ad20d94d786b4f162ae2c957a08d1e78258cde5bf3af62e956c4f5e12a2ec9bd8ba51702459ce01167393d596b8ee51ea0c92374609d182357ab8b715ed2847354b125a11b29674695c8e3f54894f1e12d2c596b004e7340129df57f36f95e8dab 0xd673e3ec58d8ff166e3fc9bd4ace5ea3fcbde0d19ef23d459c0048d356fcead97fa3352b594a9fb22f52b376a932562a4ec57b420944d1b263846d14e10824134ad1da02457ce4b5e12e1b926741c4c992d574a01167bc0259ef46c9cda5f98cd5be3b353b4568 0x4f671692837458fe5ef21b32598f651703459ab8b0d1e53d49674f52d661c345b04e737e0c12398fb11763e957c8fad5f22b357a8fed6700345bc8b0d5ed2c39484b0e1aa3f98de0d62f7a3fb9ce8b8d1643458ce57632ad2b386a824c51c039cdf0d66fbc03459c) (l 0x4a6fbd5d9b684b6ad190a1234971daae2c946a86e49e22d94784a965e01257ab870966d09123546d5ca0123bef468dc963b967a46ce4a12b394a46c9d192b385604d167a4f98ce82504dd2b37688fe5f3a3e957d4b56d29083512004efbd2a38454a8e11a3d9578 0x5173be0c124557b35ae1b94685315e292b693a4b6acd92a45368b24d220913460491eae19224587709a52a694800577bd2a6734877095e2dc57a0919ef01478cd4b5e1594d8a68055ef781247bc53632ad07243604963352c594a87249ad2d6b3a41848d15e9b6d 0x92f3a2c4379009226c1269ab0051a6d4a596700d173c014def5fef23a1c425b535b2252a476853565ee2dc38a4b560ee5e968c005277c249def00927780249bc08d9eac1249ef4b56ce94d5c688b70d5e1c2457575e1aa2c53ab00917392a6938830496e1b946a 0x872c9660b123404deaf24c569b4611cd63d956b8f65ead3c587a04d17bd3c598a4f62da91a45234ad1ce13d586a4f66e28019bef93a55ec1234cf0515eb13d8c7a4f161ed3c487a056737c12345d0566fbd3d786a93ed6721b523953565e01459ab87152252d793a 0x5366de23c46ab8f15eae4f58de83148d03568bc4e99d221b936846d64a20951478724d161c93684615cda1c93578724d1d28354604d63781357ab04d737a5db78a872c9263cb49a4f5a5221b937a048d6ac15bdef04d16f013459b04d16fe1b534986d48dc02369b 0x86cc9153d5c4a00566ad3c456704d22763dc49b8fd67795ecd8b86d491c01369b8f151e8023bcf008d6ad3d6c894f5b1263c5489004d73401369c4f56d1e5fc9bc4f5711e3f5cde4215c8d2b694800d737908361281d448e09534711e2f7a1c43598710de21b9478 0x46c9d222b567a42494d90625144ada52a1d235c08da6f0025bde4f55d222eb57c0966b3a2cb359008e2760952344ed21e8045bce8b14dee0b5239004d1792d596a46d1ca23e548d4b52da92c39ab531a6292d496a8fb12763c548b8654d201249ce97ade323e567c 0x49a710826138b952260952474b1262d2b45388b711ed2d6c4882484d825bdef4b5711d2d5b478b15a6e06513404d173a2ec47b46098d1194537870916e2c459b93ade315fce8d8b2cd262cb49a86c8de4245bcf4e915a15eac8d8b2d16a1b234508d16fd062312))
(n (l 0x57af62a2c93594f5711812479f46960920c91588764dea0c91454f6711a4f97cd4f15dae2d935893f67393d5c8a4b531e829bdef026f7bc0124df4b525e93d4b6a46c91a21c239b8bb17342349cd4b115640125df8b552322dc3498b7126e2c539b4f525a823489d 0x57671ac2457ab8ae51ea0c94574ad259c01289c86e49a22d956c5fe76f96fcdbe8b65eb13c7a4b8b656322d93488b6523209234508d63360923478b651622d945c57b35ed2d7c564b671192d7c450926f3d2d9c4508d1e7e0c924557efa295e9b8a8b70e6e2dc45b 0x8ba56362c956a4f5e92d1a27455fe7aad3d784b8b90d642358de00d16794d7c6b82484e24e97cd4b165a12c586a4b122ad2c59ab429144802479c8ae4de0249bce08d273801349c8708d242359de09163794d596b9771aad5e7cad0126f380259ce8b91e313d4968 0x8fd16715e9c6d579e9b57f9cae575e9a13d9c4882485211b25484608d182357ce539f2340124ab57f3ab51825468b115ed08561397a62b51b572687256ad0a152382508e01578ce8ba4de22e94684b1611a5f978e8ba55e14d786a57e7b362c934b8ba5eb53d584b 0x4b4e1ea0c934583244d63fe9bc4ade1aa2e34898b8d6362e378c0d163340358cd4b121ea0b91238fe6f3a0c935b830d66e0c239b870926c347abc8b0d26e2c36ab00d67340123df8b4de320c31248ff26fa3dc58b4b4e5e12d3b780d1aaf13d9c788f926f60c4123 0x86d095c014bcf8fb1168359acf8f7116a3ec57d004f7be193248870c9ec123bce004f37c359abc4648d1401269b00d6f38035cef53669a22b349a8fee6b0035bcf8acd1662c367b97f1f78357ade00e6f3a2c368b8f951662e35bd4b0e5622e358c8fb56323ed59c 0x8fe5e3a3e45bc4611c98478bce4f62d691b264846cd8a12c378b0d166fc349cdf4a8e1593d785a8fe5e311a7826005e3360c9138468e094358cef4b15d2e1b92584b4f1613c49684f1255d184725004de713d7c454a0dd592d3c5604d63363c458b8f516312b3567 0x519e401458900515e4013789004d9e4013589004d5e40127890049a2401267900496240125790d1ef383478ce004ef383458de428d44a1c937a5355dad1a352497a5eb23e97ad4b0dd2d2d584b4284c921c93ab4a8dd151a37244f122ad1935284acdd193d7b5a) (l 0xd5e7803579c00d5e2403567900d19e403458900d15e402679e0099e7002679b0095e7c02579c0095e240256790091e240246790091624024579008de24023689008d9e4023589008d5e401679c0059e6c01579f0055e7801579c0055e6c01578900559e4014789 0x499e6c1258ab049627812589c0495e7c12579e0495e7012579b0495e2412567904922ac12478904919e412458904915e4123789048da24123679048d624123579015e2ac0569bc0159e7c05679e0159e7005679b0115e7c04579e0115e7004579b0115e2403579f 0x559e6c1478ab0519e7014679b0515e7c14579e0515e7014579b0515e241378ab04de27013689c04d9e7c13679c04d9e6c13589f04d627413589c04d5e7c13579e04d5e7013579b04d5e2413567904d19e413458904d15e41278ab0499e7c12679e0499e7412679c 0x915e6c24578908e2af02378ab08da2ac23689e08da26c23679f08d9e7823679d08d9e7023679b08d62ac23579f08d5e7823579c08d5e6c23578908d59e42348ab08d1e2423468908d19e423458908d15e41578ab055a6f01568ab0559ef01567ab0559e7815679c 0x959f382567bc0959eac25679f0959e7825679d0959e7025679b0922af4248abc091e2ac24789f091e27824789d091e2702468ab091a27824689d091a26c24679f0919e7824679d0919e7024679b091627c24589e091627424589c091626c24579f0915e7824579c 0xd1e27034789b0d1a2ac34689f0d1a27834689d0d1a27034689b0d19e7c34679e0d19e7434679c0d19e6c3458ab0d1627c34589e0d1627434589c0d1626c34579f0d15e7834579d0d15e7034579b0d15e24278abc09a27bc2578ab095e27825789c095a6f02568ab 0x159e6f05679ab11e2af0468abc11a27bc4578ab115e27c45789e115e27045789b0de2af03689cf0d5e2ac35789f0d5e27835789d0d5e27035789b0d5a6f03568ab0d5a27435689c0d59f383567bc0d59eac35679f0d59e7835679c0d59e6c348abc0d1e2ac34789e 0x419144d06451222af7bc78abde15e2af4578abc15e27bc5789cf15e27385789bc15a73bc569cde15a6f78569bcf15a6f38568abc15a27785689bc159f3bc567cdf159f378567bde159ef3c567bce159eaf05679ef159e7785679cf159e7385679cd159e6fc5679be) (l 0x830d9e60c267983059e60b367942c4e2a0954678254d9e095267825459e093167824c55e092567824919e0924578248d5e092167824855e091467824515e0913688244d9e091357824499e0912574248da1092367424559d0914674244da1091367424499d064523 0x865099e194258865095e193567864d19e193457864c99e193258864c95e19256786491a2192467864915e1923788648da21923678648d62192357864895d194567464d59d19346746495a1192567464919d1923684648d9d1867344619c91186723459148e0c9567 0x8a4d5e22935678a4d1e22934688a4d19e2934588a4d15d2946674a515e12945684a5159d2935684a4d59d2934674a19cd1264534877159e1c5679870d9e61c267986e5e2a1b2679865519e1953788654da219536786549a21952678650de21943678650d5e194268 0x8ad5e2a2b57898ad59e62b548a8ad4e2a2b46798ad0e2a2b378a8acd9e62b348a4ade6292b698a4ad9e292b598a4ad5e292b498a4ad1e292b458a4ace6292b378a4acd62a2954788a5519e2953688a54d9e2945788a5115e2943788a50da22943678a50d62294357 0x4ed1e293b458a8e919e63954788e551a23954678e515e13945784e515a13945678b91a262e46798b8da262e36798b7159e2d36894b6f1292dbc484b6f11d2dbc388b262ae2c95678b159e62c46898b119e62c36798ae5e2a2b968a8ae562a2b95678ae522a2b938a 0x8f7159e3d46894f6f15e3cb6798f2d5e63c98ab8f259e63c95678f162ae3c56898f159e63c46898f119e63b978a8ee5a2a3b958a8ee559e3b948a8ed5e2a3b568a8ed59e63b548a8ed1e2a3b468a8ed19e53b798a4eda6293b678a4ed66293b578a4ed5a293b498a 0x932d9e64cb57993262ae4c967993162ae4c57899315a264c567992e5e2a4b968a92e562a4b578a92d5a2a4b567952de6294b698a52d9e294b598a52d5e294b568a8fe55e63f56898fd59e63f46898fd19e63ec6798fa5a263e56898f959e63e46898f919e63dc789 0x972da6a5cb67a972d9e65c98ab97259ee5c967a97199e65b978a96e5a2a5b967a96dde2a4fe67993f19e64f967993d5e264f567993b1a264ec6799395e264e568993959e64dc8ab9371a264dc6799355e264d5689536f2694dbc8a536f1e94dbc78536f1a94dbc57) (l 0x97ed9e65ed67b97b1a765ec69b97b1a6a5ec67d97b19ee5ec67a97b19e65eb69c97ad9f25e967c97722ae5dc69b9771a6a5dc68997719f25dc67b97719ea5dc679976d9e65d98ab576f2695dbc8a576f1e95dbc78576f1a95dbc68576f19d5d9c675766d9e5cb789 0xa3e6afa8f9abc63f7aad8fceab63f36ad8f9eaba3b2af68e9abda3a6af18ecdab63a76ad8e9cab63672ae7e98ab9f722ae7d98ab5f6f2297d9c899f262ae7c989b5ee6a296e78cd5b9e2f56e78bc5b9e2b56dbc8a9b262ad6c78ab97f99e65fc69b97f19e65fb69c 0x531e1a92d7a3b04d26fc23689f864891c12489f049226e192267049a2ac125bde976da692d9c489fb62ac567def0499eae2dc5688248d2108123442090d92c674a57a35aa2dc358424d19e2dc58b09e2f792dbc7809e2af52a56348b2d9e52a59344b6f0d19dbcab 0x8b24d692c583b8b64ead4c57ab4b1a8ee1c936a115ef3a192248531a5ec236abc83049261dc47a4b5a4e14d698a05162ac1467ab872519e0c115b877166a6f9ade87711661dc47b4b114ed2c473b53565f108143600922ad6ebc8d41894912c783b82449612d783b 0x93a56321c22590092af0147abc87151e61c524686d4a261c427b8710de61c424b93b19ea4ec68a116f3bc125bef115eb792d9c38871496e2b534697adeb41259df5fe76b91a59380091aae4ed57b005337e2c43ab936d5ea1dc24b159eb3d2b493a93a55f52d573b 0x57af234147bce4f6f2710823454f1e6292b46388f651a012389c8f11ead3d9c8a932de2815bcef4f9ee35184523048e2ae1b94570515f381569ce048d7361c5239048e27448cdef87648e13e8d6b048de7412389f0e2b7bc1239bf048d2fe1c95670559e7c1467bc 0x86e4da93b6748824559d081523872562c135bde420588d3c698b8715a2d08142304d9e791b562800517be18723457af1b412468904d5f3a1c934b53ef2b54d5768576f1a55ecd9b4f66d9e1dc57a82548d93d6c8a86d4e261b5679831456d7f9cad536f19c137bcf 0x87149253d5a474f6f11e3dc47b5ff36b95dbc794f5b1213d6c47016f7bc05bcef5366da23e59bc82549a00458ce8770d621dc49b830466e0c149b4ed61e813789f8710a6d3d4b7a11e2f3c13589b932de264f5bde8724dad0635244204d150813240091a263c948a) (l 0x1173bc0567ab011737e1b523a814448e1c534b8f952f24e56bd871492e3e54bd8f9523013489c8f719e63ec47b8f951f013bcef4acd1e61b5236536f1a14ebc7d8fad1f0023bef871166d3d4c6787148d23f549c87709221dc5788fb52300235df8f552314e9d8b 0x8308d6e2dc45a8308d2d2a49578b2d5e823489b4b5b1262e537900973be1c247908d9f3a2c58ab00d22ae1d23794649518368abc97f1efa2dc6798bb15e823bcef4f6f1213d596882d449825bcef095eb7a1b23594b5b22508671283159e60c235908d626e0c4235 0x8f15e291827344b1a5222e56798b967352b49380966af01345cf46498de2b467a8ad1e2a2e547c8ad5a2a1923464b5b11c0124695ff3a28045bde6bef77a2dc46746c96292d4b674b5319e5cb689091e26c25789b0096f392a59478bb116a2eb45c8bad1f13a4768 0x83105652c45684a920d24d958993b56322d458c4b53168478def53671ee4dc58b8b51e304578cd9365eac2349de08d177a2e54bc8b952f62c534b9396af02345ac830966d2d4b788f122ae2dc3458bb12762c439b8748e2401345d4b525e14d5c8b8b14e2e4c568a 0x8d227d2d5c6a535f2ad4d5c7b468a0d60c9128535f1692a783557e737802459f4b5712a2ed45b830851e2dc45887091652d9b56009633e3d547887649221d93488f652321d923553572ae4f56894f1652a1d947a57a75ae5d968c93a5ead08452301162741578cd 0x4ed1a292d9b464609cd54d7c588a54d14569def4ad64dd2d4c684b525a12c784b4f631aa2c94598f559e52b59785bb36ad3c6a4b8b655a93c564b8b64de22d957c4f15d2e2d957a8b651aa5f98ce41cd45209235882489622d978c092737c01348909163342349cf 0x8ba52362e945d4f515ac23489e8b151e14d5c6b428944d2a78348b916352c486a11633780249ef4ad65224dc78a8ba563219245846ca5a82458ce9fa6af02478be93b1e2e5ec7ab93b1670245cef4f571ad1b368a4f56d193c594893715f002379f82e48de0b923a 0x4ad612a3e94bd82e48e001459e05167bc0149de4b671a94d576a9371eae5d96ab8ed51a12b78464b1e1192b5746535f1a22e94bc8ba52f507231646cd1a002459e46cd5a22ec9cd4f6ad1a8f9ace4ade1162e957d5ff7aad3d574b8b916f609416700927362e49cd) (l 0x8fd277801234a8fa51f0256bde46ca5213d6b4a4208c511b462842094d22c948a8ba56f22e947c81444901357de4ad24de4e967946491a22e457c0049a797f9ebd4ed651a2c968a0095e79182534824449e2e47bd87119e61c93488fa52353c486a8fa51a13c5846 0x4ad255c349bce095e2fa7f9abc00d67be2c358b53a31ae3fe58c8ff673803459f4b0e1e95dac6b4b4f1ea3eb78c4b125ed2c59788ff9670349def8324d612c387b8fe56f23ec5cd97b1af63fc5ce8f2da262933678bb0e755ecd6a4ace55e3fd59c8fb11723f459e 0x4d3363ed57b874c9700139de8b0d5e8123bde049273e0c3139424919e1c9359464d49838bdef97a5e2e4ec8bd00d22715d8b7a00967795e9b7a8fb516c345cdf8b8d5f209312600d5e6e3ec57b825451a3cb67a0d19eae0751244b4ed9e2e39cd4b125603458bc 0x8f715e51837464b4f1a20c93574b4e5a23fc579931d9e401379f4f531a118372567ef338345acf0d1e27e9fecde049627c12589d8f51626194234874ca721d93588650d620c313b86cc8d0123bcf8f715aa1932464a95da003bcef830c8ec0135ce4a4d5e0578abe 0x8fd27353c7a5b8fe5f352d3c5a4b4e1a93d9b5a052737d3c495a4f531691a4825832452012579d4b1e92e3d97ac4b1612c1238cd468e0980138cd004e77c0239df4b1592c1239df8f655b23d95685ba36ae0c12470d5aaf13d7c5a4f66d141278cf4f671163dc57c 0x9ffa3363e767982504a0047bde8f25a2c2578ef4b0e1ac2378ef4ede15a3e95680d5a2790712234f121ed3d9c8b93a62f12b57688f915f001479e93a55e63e47bc824848d0834124b11e2c347cde42049153d9c6b46d59223c968a8f256290423128fad17001359b 0x824d15c0134ef0d5e2fa1b36799315e2a3cb45a8acda292a39480d15f3a3ec7bd0de33790a34128250de10a37128f211ac238cde4b0e2ac3578de4f6ad590a23148f211e92d456b8fa51752d574b4b55dae3e978d5315da81258ce428508d1a472387252ae3c9579 0x12b487a0d22f792934578f923362e37bd4648d5d1b5748824c95d2c598b824d59e093128) z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x246abcef79ad19bc259c25bc359b8acd78bc45bc34581259123557bc45789bce346a24591257578c2379abde89bd578b67ab234959bd124979cd9cef35bc1234124548ad459c239c0135023579ab013449bc2457578a35780123235659cd23576abd89adcdef23452346345939bc29bc89cd359c68ad9abc9cde3457235959bc 0x57ab58bd79bd235c6abc249c347859ab1359014957ad248a8ade458a29cd79bc457a379c347939cd69bc7abc348a1357019c1279349c345c9bcf346b38ad357b01391256345b2347459b236b346759cf35680124239b234878ad78ac1457467a235b1247279c34686abe129c236a234a2578124689ce8bde2378023467ad59ce 0x145367a19cd3abd58ad467b46ad23bc389c0239459e358a489f356a49cd059c89ac24589acd4abd24bc78cd2468159c12bc478a125b012549ce478b235889de0136049c1239347a125c15bc8bce039c029c245b13562367238a134589be478c68bd6acd139c39ce025958cd78bd2368245c45cd246b0246259b2478479a378c 0x2567bcdeabcd9bcd8bcd89ab7bcd78ab679c678d678a46784568367834562678245613791278259e146a57de79ae57ce389b5abc47bc578d349b13bc12360236129b368a0249489a12690359345a127a234b59ad9aceacde359e247a367b24790245468a68cdabef478d35cd2389237a457b68de357c45ce357a378a379a9bde 0x789a6bcd68ab679b679a678c678b5bcd46894679456a3bcd3689367926892679289b8cef378b35cf39cf014667bd8cde489e245a146867de58de9def59ef234c49bd48cd56bc89ae5cde128a1347256857cd7bde68aebdef48bd345e457d3469124c126736ad7acd01591467389a279aabce257a489b579c4579357935672579 0x369c0137237c49de49cf35ce89bc35ef359f389f39bd58bc235a147a69cd67be58be457c57bd09bc459f125d245e25cd124b236912cd035634cd5bce45cf136759ac456b134947bd359a159b359d134614cd489d4acd2467149c14596abf0348034615cd1479348948ac589c589b567b458935893569569c8abd8abc789d789b 0x57be05bc479d34bc235d79de059b69ac368b5abdabdf02379cdf37ad015c257b246c269c125a129d36ab247b568b569f124a145a0256269a01bc015b456d47ad589f589e589d579f579b579a569b569a567c567a256915691567057905690567579e1579789f789e789c689b689a56784bcd47894567378916791678279b37bc 0x349347c8ace37ef045728ad239e6bce278a1258379e6ade8abe47cd479f9ade013c4569014c03bc23cd39ef57ac459a679e137813897bce0459458c258b137a138a49ef157a48bc479c257c468d356b56ab278c89cf567d248c59de68bc) z z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x5679, 0x5689]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 7 9) false) fun s =>
  bindOpt (addLit s (tri 6 8 9) false) fun s =>
  bindOpt (addLit s (tri 4 5 6) true) fun s =>
  bindOpt (addLit s (tri 8 10 11) false) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 9 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 8 9 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 6 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 11 12 13 (by decide) (by decide)).trans ha.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x49868 0x6b069 0x1d826 0x21826 0x2183a 0x4a86a 0x5086a 0x50894) (l 0x6606b 0x6c06b 0x73095 0x730cd 0x1e828 0x22828 0x2283c 0x4b86c) (l 0x5186c 0x51896 0x6706d 0x6d06d 0x74097 0x740cf 0x740db 0x159a2e) (l 0x37065 0x4d08f 0x4d099 0x8d10f 0x8d119 0x4c86e 0x5286e 0x52898) (l 0x6806f 0x6e06f 0x75099 0x750d1 0x750dd 0x15aa30 0x5389a 0x166a32) (l 0x166ab6 0x9b129 0x9c129 0x9c137 0xc8183 0xc9183 0x1001f1 0x141275) (l 0x142275 0x142283 0xa3928 0xd0982 0xd1982 0x1079f0 0x1089f0 0x108a0e) (l 0xa5946 0xd0990 0xd9137 0xd9191 0x15ca34 0x167ab8 0xa5938 0xa5948))
(n (l 0xd1992 0xd29a2 0x109a10 0x14ba84 0x14ba94 0x199b30 0x1f4be6 0xc9139) (l 0xda139 0xda193 0x15da36 0x168a36 0x168aba 0xd214b 0xdc14a 0xdc1a4) (l 0x11ea24 0x11ea38 0x15eaa8 0x160aa8 0x15ea38 0x169a38 0x169abc 0x15fa3a) (l 0x16aa3a 0x16aabe 0x160a3c 0x16ba3c 0x16bac0 0x1c6375 0x1c7375 0x1c738d) (l 0x1840d803 0x22c0d803 0x1ac17803 0x25417803 0x28426803 0x18c0f805 0x2340f805 0x1b419805) (l 0x28c28805 0x1941280b 0x23c1280b 0x1bc1c80b 0x2942b80b 0x20817 0x29c2f817 0x68c2f817) (l 0x8442f817 0xcc42f817 0xf9c2f817 0x68c3482b 0x8443482b 0x18c10807 0x23410807 0x1b41a807) (l 0x25c1a807 0x28c29807 0x1941380d 0x23c1380d 0x1bc1d80d 0x2942c80d 0x21819 0x29c30819))
(n (l 0x84430819 0xf9c30819 0x68c3582d 0x8443582d 0xcc43582d 0x19414811 0x23c14811 0x1bc1e811) (l 0x2281d 0x29c3181d 0x8443181d 0xcc43181d 0xf9c3181d 0x29c32823 0x68c32823 0x84432823) (l 0xcc432823 0xf9c32823 0xd183f 0x10883f 0x19883f 0x1f383f 0x8ecd083f 0x4e45385d) (l 0x18c10809 0x23410809 0x1b41a809 0x25c1a809 0x28c29809 0x1941380f 0x23c1380f 0x1bc1d80f) (l 0x2942c80f 0x4cc4180f 0x2181b 0x29c3081b 0x68c3081b 0x8443081b 0xcc43081b 0xf9c3081b) (l 0x84c4581b 0xccc4581b 0x4d44581b 0x68c3582f 0x8443582f 0xa543582f 0xcc43582f 0xf9c3582f) (l 0x4e45084d 0x19414813 0x23c14813 0x1bc1e813 0x2281f 0x29c3181f 0x68c3181f 0x8443181f) (l 0xcc43181f 0xf9c3181f 0x84c4681f 0xa5c4681f 0xfa44681f 0x68c36833 0x84436833 0xf9c36833))
(n (l 0x84c4b833 0x84c51851 0x4e451851 0x29c32825 0x68c32825 0x84432825 0xcc432825 0xf9c32825) (l 0x68c37839 0x84437839 0x4e452857 0xd1841 0x108841 0x198841 0x6d494841 0x8dcc1841) (l 0x4dc4d841 0x8ecd0841 0x4e45385f 0x19414815 0x23c14815 0x1bc1e815 0x2641e815 0x2942d815) (l 0x4cc42815 0x22821 0x29c31821 0x68c31821 0x84431821 0xcc431821 0xf9c31821 0x4d446821) (l 0x68c36835 0x84436835 0xa5436835 0xcc436835 0xf9c36835 0x6944b835 0xccc4b835 0x4dc4b835) (l 0x4e451853 0x8f49887d 0x29c32827 0x68c32827 0x84432827 0xcc432827 0xf9c32827 0x69447827) (l 0x84c47827 0xa5c47827 0xccc47827 0xfa447827 0x68c3783b 0x8443783b 0xa543783b 0xcc43783b) (l 0xf9c3783b 0x6944c83b 0xa5c4c83b 0xccc4c83b 0x4dc4c83b 0x84c52859 0xa5c52859 0xccc52859))
(n (l 0xfa452859 0x4e452859 0x8f499883 0xb0499883 0xd1843 0x108843 0x14a843 0x198843) (l 0x1f3843 0x6d494843 0x8dcc1843 0xdb4f8843 0x4dc4d843 0x8ecd0843 0x84c53861 0xccc53861) (l 0x4e453861 0x116599895 0x8f49c8a1 0x29c32829 0x68c32829 0x84432829 0xa5432829 0xcc432829) (l 0xf9c32829 0x69447829 0x84c47829 0xa5c47829 0xccc47829 0xfa447829 0x4d447829 0x68c3783d) (l 0x8443783d 0xa543783d 0xcc43783d 0xf9c3783d 0x6944c83d 0x84c4c83d 0xa5c4c83d 0xccc4c83d) (l 0xfa44c83d 0x4dc4c83d 0x6945285b 0x84c5285b 0xccc5285b 0x4e45285b 0x8f499885 0xd1845) (l 0x108845 0x198845 0x1f3845 0x6d494845 0x8dcc1845 0xdb4f8845 0x84c4d845 0xa5c4d845) (l 0x4dc4d845 0x8ecd0845 0x69453863 0x84c53863 0xa5c53863 0xccc53863 0xfa453863 0x4e453863))
(n (l 0x109d09897 0x8f49c8a3 0x69453865 0x84c53865 0xccc53865 0xfa453865 0x4e453865 0x116599899) (l 0x8f49b899 0x8f49c8a5 0xdc949 0x11d9a3 0x1ad9a3 0x2089a3 0x16aa11 0x1b8a11) (l 0x213a11 0x1c4a95 0x22cb31 0x8f4da929 0xdd51b983 0x10ad1b983 0xe355d983 0xe3d689f1) (l 0x1115689f1 0x117db69f1 0x8ecd289b 0xe254b89b 0x8f49b89b 0xdd51d9a1 0x10ad1d9a1 0xe355f9a1) (l 0xe3d6aa0f 0x117db8a0f 0x8ecd28a7 0xdc5098a7 0x109d098a7 0x1165998a7 0x8f49c8a7 0xb049c8a7) (l 0xe3560939 0x1185c6ac1 0xbc01822 0xcc02822 0xd403822 0x19c57002 0x19c59004 0x24459004) (l 0x19c5c00a 0x19c60016 0x19c5a006 0x2445a006 0x1840c8aa 0x1ac168aa 0x18c0e8aa 0x1b4188aa) (l 0x25c188aa 0x194118aa 0x1bc1b8aa 0x17c0b8ac 0x1a4158ac 0x18c0e8ac 0x194118ac 0x1bc1b8ac))
(n (l 0x1f8ac 0x17c0b8b0 0x1a4158b0 0x1a4158be 0x1ac168be 0x1b4188be 0x1bc1b8be 0x4acaa004) (l 0x68c33952 0x844339ba 0x844339bc 0x844339c0 0x7c41fa02 0xd404824 0x1f404868 0x20c07868) (l 0x21409868 0x1a45a008 0x24c5a008 0x1a45d00e 0x1a46101a 0x24c6101a 0x1a45e012 0x1a46201e) (l 0x1a463024 0x1840d8ae 0x18c0f8ae 0x2340f8ae 0x1b4198ae 0x25c198ae 0x28c288ae 0x194128ae) (l 0x1bc1c8ae 0x2641c8ae 0x208ae 0x1840d8b2 0x22c0d8b2 0x1ac178b2 0x194128b2 0x1bc1c8b2) (l 0x208b2 0x1840d8b8 0x22c0d8b8 0x1ac178b8 0x254178b8 0x18c0f8b8 0x1b4198b8 0x28c288b8) (l 0x1ac178c0 0x254178c0 0x1b4198c0 0x25c198c0 0x28c288c0 0x1bc1c8c0 0x68c34950 0x4e44f996) (l 0x844349be 0x844349c2 0x844349d0 0x9d420ac4 0xf40a826 0x2140a86a 0x1ac5e014 0x1ac62020))
(n (l 0x25462020 0x1ac63026 0x25463026 0x28463026 0x1ac6803a 0x194138b4 0x23c138b4 0x1bc1d8b4) (l 0x2641d8b4 0x2942c8b4 0x218b4 0x29c308b4 0x18c108ba 0x234108ba 0x1b41a8ba 0x25c1a8ba) (l 0x28c298ba 0x194138ba 0x29c308ba 0x1b41a8c2 0x25c1a8c2 0x1bc1d8c2 0x2942c8c2 0x4bcb3020) (l 0x4bcbe052 0x4bccd0b4 0x4bcb4026 0x4bcbf058 0x4bcce0ba 0x4bcc0060 0x4bccf0c2 0x4bcc106a) (l 0x4bcd00cc 0x4bcd10d8 0x4cc41956 0x68c35956 0x4e450956 0x4c43e95c 0x68c3595c 0x4c43e964) (l 0x4cc41964 0x68c35964 0x69450964 0x4e450964 0x4c43e998 0x4cc41998 0x60c21998 0x4d445998) (l 0x4dc4a998 0x4e450998 0x844359c4 0x844359ca 0x84c4a9ca 0x844359d2 0x7c421a06 0x8f497a06) (l 0x9f43ea2c 0x9c42ca2c 0x9fc41a2c 0xa8481a2c 0xa5c4aa48 0x9d421ac6 0xcc435ae4 0xccc4aae4)))
open T8 in private def ml1 : T8 := (n
(n (l 0xcc435aea 0xccc4aaea 0x1b463028 0x25c63028 0x28c63028 0x29c318bc 0x1bc1e8c4 0x2641e8c4) (l 0x2942d8c4 0x52436904 0x4c4b4028 0x4c4bf05a 0x4c4ce0bc 0x4c4ba044 0x4c4c0062 0x4c4cf0c4) (l 0x4c4c106c 0x4c4d00ce 0x4c4d10da 0x68c3695e 0x4dc4b95e 0x4e45195e 0x4cc42966 0x68c36966) (l 0x4dc4b966 0x4e451966 0x4cc4299a 0x60c2299a 0x4d44699a 0x4dc4b99a 0x4e45199a 0x844369cc) (l 0x84c4b9cc 0x844369d4 0x84c4b9d4 0x8f4989d4 0x7c422a08 0x84436a08 0x8f498a08 0x84431a2e) (l 0x84436a2e 0x9cc31a2e 0xa5c4ba50 0x9d422ac8 0xa5c51ac8 0xcc436aec 0xccc4baec 0xcc436af4) (l 0xccc4baf4 0xccc4bb28 0xcc436b64 0xf9c36ba2 0xfa44bba2 0xf9c36baa 0xfa44bbaa 0xf9c31bde) (l 0x99974 0x4ccc0064 0x4cccf0c6 0x4ccc106e 0x4ccd00d0 0x4ccd10dc 0x68c37968 0x4dc4c968))
(n (l 0x4e452968 0x4d44799c 0x4dc4c99c 0x4e45299c 0x844379d6 0x84c4c9d6 0x84c529d6 0x8f4999d6) (l 0x84437a0a 0x8f499a0a 0x84432a30 0x84437a30 0x9cc32a30 0xa948ca30 0xa1452a30 0xa9c92a30) (l 0xaa499a30 0xaaca1a30 0xa5c4ca5a 0xa5c52a5a 0xa5437aca 0xa5c4caca 0xb0499aca 0xcc437af6) (l 0xccc4caf6 0xccc52af6 0xcc437b66 0xccc4cb66 0xf9c37bac 0xfa452bac 0xf9c37be0 0xf9c37c1c) (l 0xf9c37c4e 0x4e453980 0x6d49499e 0x4dc4d99e 0x4e45399e 0x1089e2 0x88c94a0c 0x8dcc1a0c) (l 0x8f49aa0c 0x108a32 0x88c94a32 0x89ca3a32 0x84c53a32 0x9d55f19e 0x9d56a20c 0x13aa32) (l 0xa0c4da32 0xa948da32 0xa1453a32 0xa9c93a32 0xaa49aa32 0xaaca2a32 0xb049aa90 0x14aab6) (l 0x14aacc 0xa9c94acc 0xaecc1acc 0xb44f8acc 0xa5c4dacc 0xaaca3acc 0xafcd0acc 0xb049aacc))
(n (l 0xdb4f8b2c 0xdb4f8b52 0xdc507b52 0x198b68 0xd0c94b68 0xd5cc1b68 0xe153ab68 0xd1ca3b68) (l 0xd6cd0b68 0xe2549b68 0xd5cc1b80 0x1f3c08 0x109d07c08 0x1f3c1e 0x1044d0c1e 0x1f3c50) (l 0x8f4d9a00 0x8f49ba0e 0xaa49ba34 0xe2d52b20 0xdd51ab20 0xe355cb20 0xe3d67b20 0x4e4dc148) (l 0x8ecd2a10 0x8f49ca10 0xa5d6a210 0xaa49ca36 0xb049ca94 0xb049cad0 0xd749cb30 0xb056a212) (l 0xd75b8212 0xd75c4296 0xd75c72d2 0xdd51eb32 0xe3560b32 0xe3560b6e 0x104e2c332 0x104e222d2) (l 0x104e2f36e 0x104e30386 0x10ad1ebe8 0x1175aebe8 0xb04dca3a 0x6005f 0x35061 0x107a0c) (l 0x198b2c 0x2e03f 0x5f03f 0x5f05d 0x2f041 0x60041 0x30043 0x61043) (l 0x61061 0x31045 0x36045 0x36063 0x62045 0x670c5 0x62063 0x6d063))
(n (l 0x6d0c5 0x6208d 0x740c5 0x63065 0x6e065 0x6e0c7 0x750c7 0x94926) (l 0xc0974 0xc1980 0xf89ee 0xa3944 0xcf974 0x1069e2 0xa2926 0xcf980) (l 0x1069ee 0x1089ee 0x108a0c 0x1f3be2 0xcf98e 0xd299e 0x1069fc 0x109a0c) (l 0x14ba90 0x199b2c 0x1f4be2 0x4c89ca10476a9ccc8af 0x101508807c8286e1304c80b01a 0x1510a4e40da3d 0x1506a16c429050dc8b40d8af 0x401004012) (l 0x1b8579993066fd6a043 0x150260a43705b15e4cd1e19940e06c8d9a2 0xa93910aaa40da11 0x260c997203626cbaac071eb551c861 0x54322102642145781b33c6d4cc939 0x54148c34244a00d99e364aa493ac0 0x150260ec149192e684061b32476fa09413210a2bc0db8f 0x4645799c580665c5460) (l 0x594204d91e27f854b51b8139 0x40541a82103e04c07010 0x2aa95681ee 0x541d83c71eaa56a9f014ca940dc61 0x20100ec2c83c27006d1e2d540c8111cc61 0x1504acc09c1b354a8e5c68a6 0x20630d9901b88a8111bb8d3022855084d 0x100804a0ec2c9030220f05793810a06d1e2d5) (l 0x1d9030784e042ac035e6cd6a206 0xa825420cc09c1b35a8641528a6 0x8412a1210a2f56a46158ca95a0828 0x10080b2045080c315e2ac0d9ad5a91854818232060414b8c 0x541d938036679c52c4854af8c98a6 0x108254242145ead471a66152828 0x804059206045080c31322ac0dad440281e3038d520660c123914e60414b8a 0xfa055c615aa13450b8f) (l 0x2ca9615e4a11ec6154e83032028 0xec8186f13206d1e8a7366410daa06 0x40381e0af27006d1ec615aa29c14918 0x2010094070110782bc9c0ab0368f630ad5 0x2507884198138320b5053118 0x7d08e4c14615a829cc0a0c 0x3b2060f09c01b47a81853918 0x202a0941383b0b240cae8110782bc9c0ab0368f6302d5))
(n (l 0x250760f09c0ab0368f56a0a6 0x8412a1210a2f45699e5a8e3552828 0x2a84857a39304b51008a740e60414a0c 0x80893814215cc9a39 0x80505902269057938142e3cccc2a37e6ed53c61 0x80403b0b20f0579380371851e2d5 0x81283b0220f09c2d40ae298c9a39 0x40941383b0b20f057938037184d9ad458c15d62028) (l 0x40201d8590222bc9c099037184d6ad4156a4014a39 0x165f40af8c2b5452b8f 0x1285952c2bc942a7418295c7028 0x20760449c461472b002b9b2 0x202a0941383b0782bc9c19e8c0b50d98a6 0x594242bdc6a3c14a81db7239 0x2ca1215e4e0cf38d4028f032028 0x10080761648181115e4e04c81b8c0b505398105281c55a39) (l 0x11d8af08646d6aa3c 0x10250224e0ba8a18881362e8a6 0x40941383b0b20f0579380511816a23c 0x543e835026095080c34762bccc9b56b8dc09cc6054caf9c281b 0x3702f71f1850206b 0x548186e05eb5499461 0x2a2600d9935aab01c79753305c853085 0x4020419030220f457ad5) (l 0x3f49cc6135ae3cc184d552d15089a2 0x151300bc0d8a4272b511d885 0x541481b2ca8e907b71 0x7a3b5aa40e30a3c 0xd40600f0365ccd90a72688d5482d3 0xa83501803c0d83a7d08ed139285aa82881c61 0x1a82701e46457a3b5ab185c523c 0xd40600f0360e8578837d08ec942d54146bd54c61) (l 0xc01e464ce2a98c0cc15d139 0x1a80c01e4644199c26cafd54c60418660cf23c 0x223ac9923b8c28f0cbaa8 0x30078dd338b5154939 0x600f1ba6711e939 0x1380f2328f4cf1b3 0xa83501803c0d86f4246716023d 0x2701e4cd6aa3d) (l 0xc10445954136 0x2701e26512937 0x7d06a0280600f0de2bc412d5 0x30078dd26ab509caa9 0x2701e2651d937 0x3501803c379a3 0xd40600f0de4d56a0c2 0x7e86e05eb551bc61) (l 0x2a3f40781b0dc0656a99844a20d1ba0c 0x540781b1302901e93905eb5041a3b 0x2a03c0d8111302901e9390b20bd6a083 0x2a06c0883d2668ec6099f 0xa80f07a4e42c81926660dc7c451b878d602a9 0xfa0300799d71f0406e06a466aa230948 0xda949 0x2a0d40d8645aa4643689715e4c842939) (l 0x2a06d6a89827264c179753305c912885 0x100803e04c0500c 0x1035014b541d1392e609c320af44aaa435c61 0x87e80d5aa1bc9c8a043aaa630083 0x1ab55c78270ae8dd0617f 0x1a03d6ab8f04e89499aa946e15dc6a0c 0x1fa09406ad51ba4e48d96922c15c32aa9 0xa8fd01e06c9c099186679063320c88dcd6c4571aa7d02059))
(n (l 0x3f40781b078aa44c8c333c8319902714e7c11ba3c2e6811c5859 0x3c132cc10638f47ab05108c6 0x352ae03c302d6446acdc5b2c4082848c859 0x40200681b5aa0f09c09904f1811eb8c 0x11570daa58470a771ce29f12901566c88c916 0x1a95701403c5788e71ca9d4811724e22d44204 0x1d128528828608a78c26b9699b3 0x2a0d56a93809ae3cf7461) (l 0x951db3004c23e301b12d264d69204 0xcc08d8a671eb58fe2a5 0x19817514ce3cfe2b9 0xd41293804d180d9204 0x36a968c26c944916 0x2a3f40680f036b543705744a88e30204 0x100401002808ad5 0x6aaa14138a) (l 0xfa0d40680f036b509cc6140a09d1e20c 0x1fa0d40500d01eb509cc610dee3c139ad3667bc632a9 0x6a06ccf86d 0xf04e4dd41899 0x3e3082712ca149b899 0x956a1390dee3c132a9 0x6a06cc989b5502be1586d 0x3f43e83504a06ca546104caa106a3c) (l 0x2a3f43e835014034078115a84e63086f 0x3407ad48c21b899a0c 0x3e81b408aa08c38a 0x1fa4e63084d71eaa5088841a06b4c19a2 0x150fa06d6a4611302901e82f5508f06323b 0xfa108a446105eaa08c23c4743400b963 0x5a84e5c708202e60ce8932 0x782747a3415f933) (l 0x500d01eb509cb8f0de6cdc6aa9 0x3501a06e3003c366aa013936 0xf5a80f0d9973716b4013a3b0660e4c0a04 0x3e83502603407ad427318037a3c71609d1d83926605542a05 0xd429825036b523023c550098b4a3b 0x2a3f4078115a84e63003d05a1351e2a9 0x1501e6d4371757162bcc18c7 0xfa06d543894663322fa7d) (l 0x151fa1f407811036b523006e09a8f15423b 0x7e80f03718013a3d0d4208682a9 0x2d47d11845398170e831f1182 0x402006811036b509c46135a09c2b839 0x1a80f5a8679c52a736609c30119 0x2010028068115a84e230a3c 0x781b186679f446147209c53b8d 0xd49c2c08c28e4269b2) (l 0x40200500d022b509c461 0x3501eb50368af8c08f0139811569cd02a0c 0x2a3f40781b5a82bd080c333c26630290472608138a709a0a455a9f 0xa83501664e3099e15e6600d864550e361586d 0x202a3f43e835016b549cc61 0x21fa0356a9398c006c32017714cc0608a04084081e132 0x3dc68270c86795d933 0xa8fd01603407ad535b1800d81746e8951186e) (l 0x547e835016b54d6b8f88ae341301b54aa7d1b86d 0x40100a8fd0fa0d42981f0160456a939 0x35971c6b2222d2 0x7e80b01e4e06183a0782e59901b33c8301388e14f181b8a043e08ddc5a3c 0xfbe66608288da678c081047a3c22c64d00a39 0x200802005ad5 0x2a1f41a80b02203407ad427209e3086d 0x202a3f43e80b5a809e30b8f0d86b457aa9))
(n (l 0x80793904e06d428ae 0x350da2bcf7a837c4e1db8c5f 0x1a86d15e60596375 0x350da2bcf7a85506f8a2fb87 0x13606e30a3c5504dcb2930 0x10fd0fa0d42980b5a84e413461 0x204c0906c8c6 0x1f32646d33c607cccc0578b74788ec558974020d447b71) (l 0x8020151fa1f41a85303e02d6a139 0x350da2bcf7be26e2a95c5c5f 0x162e50919c402e34328a7 0x802008 0x49390c80549999e 0x90a605ccf8db 0x13184298b55a821437210 0x8c24e56a1053e30986d1a2) (l 0x120949c85302a36c9980b 0x4c610d825812853036b500aa10 0x4610d8e3d02041 0xc02630835 0x4c611b60544c8625504cc05853 0x98c2b509c815042211090a3 0x300907a28cb39a3 0x60121089b863) (l 0x4c610dae3c2981514a64c1299f 0x1804c615a84e108053 0x98c21b4940b555605492a3a 0x601318554b8b 0x60a46ccc90a6 0x60131856a939 0x11856abe811809447b8f 0x4612e2289f4200) (l 0x60131856a853 0x60131856a815 0x801804c61 0x98c0b50298154780d41e0a6 0x26302d40a60551e06c0de67d06829 0x4c605a84e40a83d 0xb511e1191828edb88c6 0x23c1828edb899f) (l 0x223172dc432927 0xc0a3b3df105c3a850caa9ccb825 0x1814767be20b8750a19553825 0x1804c605a84e429815 0x30098c0b509c853 0x4ad422e2e4cd38d02a464d9aa5 0x118154917420e34be370 0x1728ec6399f) (l 0x6d453a3d6e20a063825 0x30098c0b509c053 0x4c605a819d548b522e28c0a9193348f108370 0x801804ad4 0x902a4dc9999e 0x1d2354186343e8c6 0x24d7b8d20a3155d821 0x401003053) (l 0x4a3b14605452939 0x23b24e4a154b2c470db8cbb8b 0x24828c557ae34d7821 0x802006 0x38095a814c379a3 0x12b500a8538c206d0806c 0xe0240a85347636c3699f 0xe0240a83d))
(n (l 0xe0256a01503614e3086c 0x702a0d49b816 0x2429a3b156e1d42a36 0x70124e56a01503e14e3038d 0x1003809272b500a853 0x7012054361a3 0x38095a80542906c 0x1d6a46133e1881423080c31d080a6) (l 0x801c049395a805630a3a 0x380936b1851d8657170ac62821 0x1003809272b500ac61 0x1003809272b500aa3a 0xe0240aa3b5a0840d98a60ca88e20b8722e5a462821 0x23b4782e5b899d 0x23b478dc455997 0x20070124e56a015) (l 0x38095a9184d18210dc83c2da10 0x400e024daad40291851d06c 0x27318432227465020630a5 0x109c8148c28e86e86f 0x1003809272b5230a3a 0x4a3b06a4c4cfc2b 0x801c04c614763751e2a80d816c9899f 0x10038095a91850806c) (l 0x100a2a833467037b8a 0x10038093271851e2a80a62d5f30ab4464a0cf38b 0xe0240a23341a1bc9b821 0x42720511985a 0x20144762f49b83c 0x223b0da67c9bc2b 0x4476374368a40764dc100c4 0x10038090291851d8dd478aa03699f) (l 0x505305a 0x111daa885631c1009a 0x10038090291851e2a80a46785e86f 0x16a4610dd0a8c1a0c 0x1003809272b5230a10 0x2139028aa55f8ce1a0178d7acc 0x2007272052309a2422aa42882119c3402f23c 0x4272052309f1552afdc60ce1a0178e8b8f) (l 0x20084e56a461 0xe0263019f44e59c4b89b0dc4dc93821 0x20084e56a23a 0x1c04a3c042679b8967 0x145506bccf0c4 0x51541af0dc830cb013 0x10038095a80523023b4208f15406c 0x42720511d85a) (l 0x44762906eaa80da0801e8c4 0x801c04ad40291802da10478aa1c686d33c4a053021 0x36a052302105a0aa0d98bd33c29810013 0x400e6cccf02007a1bc8d937 0x23b6e22cd1919b 0x3271811d9b307acc1b8a67166a904ca32 0x801d5419e07a1bc0f137 0x38094222985107d) (l 0x4e6301f16e0afd549ae 0x40109cad4 0x20070128f23099633867954015 0x86bd0220c334658ce2a802816db6013 0x1c7c6140818812865 0x4b8f8c2811060a602a1bc3106c 0x11022a92cc1b568137 0x4791850219e14caa51b8140c875837813)))
open T8 in private def ml2 : T8 := (n
(n (l 0x802504204144299690635a04604d864 0x20070124e56ac61 0x1c0481518d1441c2f7 0x1003809272b540a99f 0x38094208f1b881533c29911865882e1c8b821 0xe0256ac6002a07ccf2a8 0x10075aae3e22b8d02a6785320d 0x48150de29811b31) (l 0x80393971a054cf20c46acc041064 0x200e4e56ab8d02a678c1035 0x10049b333c1b410b31 0x400e0256a86d578b48c698f4081944b916 0xe6cdc68150b46715d917 0x40109c815 0x200701264cd7b8f41c681c68141802f966835 0x40b63006206f) (l 0x1003809272b540a19f 0x7326b55c7b8d042231060130f62151c89a 0x1003809272b540a035 0x8b54d9b8f88a67836a0d 0x1b3028678378c4 0x6cdc68642fca9596119 0x1003809272b540a021 0xd98140c61bd1b813) (l 0x400e64cdaad55ac6bcd9c6071a050cf0a617a08037aa8 0x20084e437937 0x40109c86f 0x84e55fb8d33c0804c236 0x802139 0x400e0249c2d402a67e30c5f57c8e10423b 0xe02459ad402ae3630a384765985199b 0x38092501b55581504229e309a3) (l 0x802015042836301a3 0x386d02a67d1d833 0x243681533e8ecceb75 0x2007012aa44b81514a67c6246034828d1cabc 0x8024942ab31ee3410a0d47259851c61 0xd61b55489702a07ccf820 0x701205452c61146e3d42829 0x1c0489702a294cf821718afc51a38) (l 0x380912e0545299f57e28d1c993 0x701205452c61146e3d3f829 0x16a0a57184651e9d6 0x2008b500a99f 0x23b14e2e4c9865 0x70124a1548db5a80545299e8c229dc6853 0x240a8a533d185c6829 0x1c049385a829453b8c23631d5e8a2) (l 0xf184108a371eb3028a85 0x400e0249c2d402a67a30821 0x7d1dc61156235c3a38 0xe2940fa3b8c214c5c8ab424234c9b87 0xe05630b8f14614565285 0x400e0249c2d402a06ccf461 0x1c4b8151822e5b8a0d 0x70124e16a01533d180108a2) (l 0x70124a154ad402a294cf46004229c51abc 0xfa3b11a2adb8a38 0x318c0f80a809 0x68cd068be28c0502d8213348215e03c 0x32600d6aa3341ae3e2294671a05052009 0x13900e67c01ad5 0x33e00c04af471a6cc8aabf 0x67c01ad441a0257a3aa476dc55f238))
(n (l 0x19f006b51068095e8ea8ea06d3441b9b8abe 0x6024b31a3 0x6024ea211 0x27201ccf80302808630009 0x3821010a14d186d 0x8e9559326e08ccb0aa8 0x27201ccf80302808630809 0x1395a84c9c6210) (l 0x46100a16d67033854160bf9d4 0x2133e02403c610284e51db8d 0x108098c24e402abf5223383e1d5 0x230805294b50f183384c75042882 0x9cad47187c5ad9ae 0x1880a49c8055a8e21c5232 0x63148464aa04cb8a 0x67c048078c20840a139) (l 0x4202403c610284e01d23a 0x522f51d80f71e05c8a925366a9d059d4 0x12868a29d66125711108c6a8e 0x31e4a1a28a759849e2138e 0x108c40284e106b8e42475860002 0x4c6125036548803754a59539b4 0x1099f01201e30814 0x4267c048078c24e56a1a3) (l 0x67c098054761b4cec2b 0x240d8078c20556a06c 0x33f1849cad5 0x1099f01201e30939 0x48078c2054528a371e804ea285 0x2133e02403c61 0x18c89cea06d6a517837929 0x84cf80718c00906948346b59681d44203755407c0daa142d895) (l 0x188b50d1a107165191935218016c1d80f 0x621880500120d2728e86e8524645360435245c8c1c2a84 0x4201c0a0025a84e51d1d4 0x234637452284 0x8403814004b509ca3a 0x1099f00e050010054764906eaa85a06ccea06f 0x3015403b12c0c8d000f 0xcf80903e008da805476599541af3a81b8f886d) (l 0x8c00500113934416d089d4 0x67cd141e717105ab2a7 0x84cf8070280096a139 0x108078c00503220d27003c8da3a 0x1099f00e050012d4 0x2100e0500123341a300ea1b371abd00797e0681415e06f 0x8403814004839b8a3341a680600be2944e51e38d5e882007aa9 0x1f028b550691500ae355aa3c) (l 0x3100a2f6664465040b41ec6495db8d 0x2133e02403814 0x2300021805994283425084154370 0x1099f01201c01139 0x4d0680514682db8c5f 0x33e02630015552295558a33483088a919598da1b8366 0x1006 0x4806) (l 0x84cf809 0x4267c03814 0x1186152cc0d860ceb06f 0x19f01001c0a939476308b3461 0x4267c03939 0x2100e3100a9280daaa453a3a 0x19f01001c0a86d552294cd213 0x1c0a8a588917500829))
(n (l 0x84cf807 0x6e3cb396528a2980faab 0x32908f03106e131185b91672ca26ca28a6 0x210065211d23c0dc262309672ca26c2b945 0x21006b50a423a4781b84c4612ce26ca22a824e3140d0a6 0x42b505223a0dc2623086d 0x8401885024290a40594748f0370988c21b1540c4 0x10803272e3c210985528cdc4167) (l 0x108145a84e51d461 0x189850a89c4d85728a37494a32 0x109484741b84c2278c0e2cb389b24e314a20a6 0x1750062142dad42908e954166 0x21028b509ca3a 0xc090a446659c0d2ab1ba515c781f 0xdd185c5a3d 0x19f0061ba30aa757e4c8e981b) (l 0x4e630aa9522069a2acc 0x27226230aa95220684dacc 0x1099f028b509cc61 0x1ad441aa15c3a3c306dc4e9374 0x19f5a88ed4288170e0691e210 0x84cf814 0xa42a84643104bb8a 0x60e8b489a) (l 0x851d2a88c25943781b 0x68d544616e426c36232 0x60551d46159c0382c964 0x428e954461 0x44e26d19095174d422f137 0x1896b2275507bd1938712a099180ba80cd4105a85 0x44e26d1909718717862137 0xc0aa3a272aa51986f) (l 0x10a3a 0x67c01a3b01eeb097c2b 0x1bc0d0db018288198c2 0x2133eaa037c61 0xcd138d0a65a4130c6 0x186227228011284 0x67c019a241a4e4078c76e81ad42b87 0x33e00d1d80f7586cc8ac2b) (l 0xd0680f758dc56a45f 0x33e00d1d80f5ec6cc8ab75 0x19f0068ec37a9401eeb17b23c1ce1b1b8ad4 0x302a8ed540981480ed6a00f 0xe3085903616a1517f71eb3817acd 0x1a25511856a0dc 0x150dc0686e8c2 0x23b06a060029a1) (l 0x11d83d0342b899813 0x302a8ed19aa80dce35c58c2 0x84cfaa8 0x154664e42d012 0x67c01abf42275c5300f 0x139553184eb8a7 0x678d54c6184c038420eb3a478017b8f 0x4267c9cc61) (l 0xc054d138f0a6b35070c617ce341b026 0xc054c9abf71e1bc612d55ac6cc5f38d44abc81380f 0x2133e4e43781b 0x180aa3b41aaa63006e03659068210 0x84cf939 0x1184b2193854ad8e90a1 0xcf8034764e053c61036295c7b8d424b30079d3 0xd069285531840db8d424494b41d3))
(n (l 0x67c0186b3ae72e0880f 0xa5718634eb2cc 0x14f185c4387 0x68349c4610b0dd0fda9101e7592d3ac5aa6c9ac84c 0xc8349c4611085c48c8586e8e311aa3947aa441380f 0xcf815250d1453b8e57e0a4939d7 0x4e05381832614c02a39 0xc055069281d6266308c3052e211aa1226420c981b4) (l 0x67c0323b1884e230026 0x60551dc602d02ed5f11724ada0dfb8a 0x302a8ec34c600525a05dabe3ae4948bb8a 0x13814e0f0c981815c75829a39 0xd0692871e0380d8843ac5c492b874feb562f374 0x341a4a04cb8f052e340701b108758b892570f1796ab74 0x20d250265c782901c210eb17124ab55baa3d 0x1099f) (l 0x27000c638ba14e8e5c6c2733917d0920d 0x8c24e00182818eafc5d0a712e8e51eb8d 0x4612503655580f006254eb8ba14eb0506b8f 0x1b927000c1301b14eb05c7213 0x27003c018c714e6c906a12888089acb70 0x3731849c2ab01e00ceb8c70362e85387d364dd160a0d 0x4611b200c14062576e3c47a0a40488c901b4 0x863093801e018eb8c2) (l 0x67a3093800631dc6a0d17429c4b8c4 0x33d184140b714ea9d1c2be 0xcf46127000c13028186e350601b 0x11d93812b17d0601a5a829d1c0ba 0x6d00c054daa0c034670538ba 0x23093800c099c6a0c03509cce0a7 0x863093801e018ebb8d 0x218c24e0078033ae0a1c620d17845c93b8f) (l 0x863093801e018eba0d 0x476255c620c14e2e966193 0x1c620c0c445d5dad4 0x8ee3093800c75c1438c418229480b70c4231f40ba 0x4a01320c14e829c72d2 0x863093801e018eb81b 0x67a3093801e018ebb8c4180683138f 0x863080f0062085291b7188480d0a60c622dc538f) (l 0x10c6127003c031d7 0x10c6127003c0301b 0x218c24e007806 0x218c24e007a0d00675c5d38f 0x10c6127000c2d0c652ca9d48814 0x849c007188e38132d4 0x431849c00f41a008eb38f 0x10c6127003c0da0d) (l 0x33d1849c08c14e06d06003064098142d4 0x33d1849c0a712e06d0600304c0a0d938d 0x8c23a4038a7114e3d0520226023c91008 0x46127001c0aacc446828ea123 0x8c24e01a20c006e3cd98c4 0x46127001d0600304c8d51e8c4 0x4a053a0c04ce385bad2 0x863093801e06c019d7) (l 0x10c6127003c0d803 0x86308074186c95ead4 0x940a70120a063a0a6e2430d62c0 0x9c00711829d0608f414808622d2 0x1b629d0600904c8f4913e9 0xcf46101e29c0d8277d030d601b2 0x11841d0995a90910403d 0x4603471c5d569acc))
(n (l 0xe1891a8155a282832971 0x8c201c0a88422ea39c3aa5 0x10c6127003c0d9d7 0x11849c0074180982c23d05ee2491064 0x431849c007418008eb026 0x9c0074180a500815 0x10c6127003c0db8f 0x9c00f00e29d06002414e38148c4) (l 0x218c24e00781b 0x218c24e007a0d 0x431849c00f 0x19e8c209d06ad457eb30d9028 0x461270aad6a2bf14e0546181a5986c863426 0x33d1849c00e00c835c78c4 0x863093800c835c79b2 0x11849c00341ae3c62aca0c404d42ac7) (l 0x33c1bc0700641a6cc14a11 0x1123093871e81d650630b2a14098ae 0x8ec0181a0ca99d5f11a 0x19e0d21b41380641ae38620c7 0x33c4e00700641ae386201b 0x218c24e00320d 0x23082771e2310308f 0x230803418e3d6b0154044d08181b) (l 0x230a0c71e3182c8a5 0x33d1849c00e00c831c78c4 0x118413a0c050e34cc426 0x863093800ce3c141b2 0x863093800ce3c142d4 0x10c61270019c7828 0x863093800c0a4d92d4 0x4612500380320c71e0a51e98241481904058) (l 0xde0182dbe7 0x10c61270019c79b2 0x10c612700196a207 0x46140cf99b70433fce0d1cb8d 0x10c61270019c7ad4 0x230a0c14e189f43e646ef89c3b8d 0x8c24e001a06404f996836e50410d1c993 0x218c24e00338f) (l 0x230be84000c8560a2 0x218c24e003028 0x863093800c81c53a01 0x23080e4188d51b82915ca2c1908b078295ae813 0x323540016c0903c 0x218c24e003207 0x9c00e00c831c702940c188d9201 0x8c2aa40720c46a8f414a0641429d698150782948c84c026e25451b5) (l 0x9420c0c46c81eb5c 0x218c24e0030a7 0x2708d5030a60a60f4d935c 0x431849c006 0x19e04e01d06828 0x27001c2c815 0x218c24e0d92d4 0x8c24e05d8075160a5ae815) (l 0x218c24e1039b2 0x843780e00e0d0d9a0d 0x218c24e10383c 0x431849c207 0x431849c20d 0x4e0070074188dc14815 0x9c00e00e830d9015 0x10a0c46a0500183c))
(n (l 0x431849c1b2 0x33c1bd5480e00e0d0d9815 0x2101c0506283c 0x8630938 0x218c200c079b2 0x19e27200c0781541ab501e029 0x154764e40789814800d6a03b 0x218c201807a0d) (l 0x477184da8a600603e2f86f186195c5c2b0d61a55d062 0x863080301e83037ad4 0xcf46114c018d9b8f5a41bd0120a1481891b826 0x431840300f 0x33c2980300e41a6cc37a11 0x19e3660f1540c6 0x10c6100c835c786f 0x5303d4224101981a) (l 0x8c200d42c2610606c75b87 0x8c24e401b8f036d15489d3 0x10c6100c835c7a3d 0x19e0068362fad40521b908015 0x431840320d 0x8c28f00a9817c46609238b 0xcf46127200c0721002a4d84c81b 0x863080671625cce028) (l 0x431840303c 0x14c00c0a883404b31c301b 0x14c00d062d202a20df181b 0x218c20180a936 0x46171e1b903043 0x4318403015 0x477184c9a3c07a2d554136 0x218c20195406f) (l 0x43184032d4 0x431840301b 0x8630806 0x4200d08809 0x4318401a0d 0x4318401ad4 0x2100e00cd9a024148dcf7865 0x218c200d1b83c) (l 0x23080771e8081e815 0x218c200c1e86f 0x8630803 0x8630aa90de055c7ad4 0xcf0a600a8dc09a0a2046cc30115 0x218c2aa41e015 0x431855483c 0x218c2d15489d5) (l 0x29518402ad4422214411d4 0x23086202ee3d0105f 0xcf0a60040516920c35e2142f0c4 0x8630aa9 0x431856a015 0x8630a11 0x431840a03c 0x10c61) (l 0xcf01557edc0eb9b271209c47369 0xcf0030da83407835 0x19e006b510080f14b10db88c6 0x8ec0186d14e068c9833 0x33c4e05381a18c04d1c993 0x2700542c8c2 0x65a84e00a8c4 0x18c3418b00131b5402dc4539b2))
(n (l 0x132016e229c0d126 0x8401ad427003d060a7 0x295600263dae2d053e06dc7b8d89b2 0x108065a84e00a80f 0x10ad42700540720d6e0b31481b2 0x4200c9c01518a039060c75808051ec43472e2db88a7 0xc9c027472e2db882811edb905193 0x8800db886302717c5ea07) (l 0x100c430b3179ac8a5 0x4200d6a13802a039061b2 0x4200d6a13802a0390611a 0x11d815052f89bac5f 0x9c0153265fc2c998 0x2100cb509c015 0x19e0062d41482771aa94c788f 0x1360de2d41e81a32629cc8998) (l 0x108062700f42d90504e0496020d 0x4200d6a13820a84106370 0x476aa4378b507a09d060c714ee2d52193 0x1eac036a830311b2 0x476aa4019360de2d41e8c341829dc5993 0x320a30d6020114ee2d5292607614cc9206 0x9c03d58014cc99b2 0x840193816a0a41eac05a4831b885303422d52193) (l 0x108032702d41483d0b6b016920c6e229845aa4 0x33071aa09c5aa50868191c993 0x19e5520189ca1171a054d9826 0x33c0196a1394226cc1483c 0x19e55200c9ca1102a20d5e01b 0x11815493957e7c5b81b2 0x42aa4032d4 0x1c78035aa0545f03405209d1a80f) (l 0x108065aa4e00aa0d 0x38f006b546ca0c364098412c036a29c0dc45 0x420196a9384186c8132c0 0x84032d5270054d9026 0x9c0155826d42cb8d 0xdb886d24e88c0d033 0x13404e188da2230a201503028 0xe3c01ad50da0f1060c505207d1aa07) (l 0x84032d5270054d90a7 0x1086d0060b909026104e3453835 0x1c78035aa03e22a07 0x4764e0ce9276588e1b738b 0x10a0622ead893b8a 0x424e003026 0x21270018d900f 0x941b20c40f5062c0) (l 0xe3c378035aa6c83103d418490b9207 0x421bc031b22be4d11883b40ccb05188a 0x21270018d90a7 0x21270018d9028 0xe3c6e8035aa1942ba07 0x38f27000d6aa0814c16d1aa07 0x424e0031b2 0x4106cc1903c03082814a3d) (l 0xcf0eb3662b81920c0300a56b013 0x2127001853a07 0x13800c09cd986240ce3506028 0x849c00614ee340aa01 0xda00c5383c88af88fe326076c7819b21 0x13800629dc683c4183188c18c2fc0d596005 0x1093800c29dc6815 0x424e0030a7))
(n (l 0x424e003207 0x273662989a3304186622f028 0x11809c0066e2820cd02736629906206330e3451458 0x46027000db88273662990620a40c66100828 0x849c006 0x849c1b271a83414193 0x849c1b271a00c620c757a19196b32 0xd900312a8344c8c75a803d5eb33) (l 0x424e0d938d00680506828 0x6789c00700631063193 0x1093840e6c9c6803 0x1b914ee356a2c1 0x212706c9c680941a03c63193 0x212704c001a13 0x2127081dc60c4 0x424e1039b2) (l 0x10938366e3506803 0x1093871a83404ad41822e509028 0x2127081dc6a0d 0x109383668316a003 0x849c1b3418b5004828 0x46026c1bd54860418669c2802028190c8b70 0x849c207 0x1093871a834d9003) (l 0x424e1c6a0d 0x21270e34d92d4 0x38f250364538604186c96a80310409a22ac0 0x21270e34d9003 0xee350623d02a26482029 0x21270e34d9015 0x71e4e053b8d4188f51b930004050870c4 0x424e1c69b2) (l 0x18e2e62cb2d 0x38f0d636c03b8d0b0b54be02805ecb047864 0x21270e340a8c4 0x23006b55201c5389771a830d9b2c0500080da0a40867119a01 0x424e1c6815 0x424e1c6803 0x4d9c6a086dc0f4b903a 0x23013614e1810320c3666d40a3e2410829600025a87bdb723d) (l 0x424e1c6ad4 0x46026c29d0338d4186ccda8147c4cb10420a00481100a3d 0xe34d981454aca0ae115 0x11809c00771a051960b5410009b8a0432c8f0c0a3823203c63a37 0x23000771a6cc0a32c16a810eb44501e45492b8a 0x849c38d 0x424e001815 0x849c003) (l 0x424e00aa0d 0x1c793800e29c0aa0c26831017a01 0x53a3d6e229417a0a05031c8a9b5 0x424e00a8c4 0x46027001c53ab947a0080da0c40882814201 0x71e01c0a88441445d69a21 0x849c015 0x849c0c4) (l 0x21270b402c83c 0x424e0171b5 0x849c02e 0x10938 0x2102a00c6223d 0x10803261115c683513631d6aa0b 0xe3c01c450de0d5050a40d62559580f 0x108030c44c11e06f06a31c32b714141ac4ab2d)))
open T8 in private def ml3 : T8 := (n
(n (l 0x108030c5114378350ca4d9050a40d62555e00f 0xe3c019161ba1956a8a412f17c28a07 0xe3c0193088a37432ad52fc0ccc5a07 0x423109b236 0x210061889823c0de0d46386526cdc50532d 0x108031888f0378350502656a86b 0x193478e341a8c66e264042330 0x30de09c8c331) (l 0x4205401a3c1d60d4630136e2cc0c7990 0x14c00d5f93071a04c4d2bb8b262c61b2d 0x2102a00c6203c 0x15006310032d4 0xa80318801954a0d 0x3188e344c07d26c8315db30 0x29400d00c4507a4c9060428b0cb441884 0x1500631003136) (l 0x150063100320d 0x840193071a0ec6307d134830c12bb660b4996884 0x1c455aa2682fa07 0x210064c1c68c646a1f44d20c304cc0c0084 0xa600711512ad513421417013 0x2118829099236 0x9c81526401d082d4 0x42054018c4) (l 0x4200c32a310c2a991b981 0x2100601814370416e2dc686d70e6c4d9980 0x1080318a0181420d 0x84018c30ca8dd6a981 0x1080318602032a0c57e6015e01b 0x1c780318a1946ec455aa2880f91614825e2fa07 0x2a00c040dd366e355e2bb12a2ec5200f 0x8401828418aa56ab30) (l 0x21006018142a9 0x11da3c6e282cce8b7 0x108031861951e093882e1c8a9810c47bdb8a0b 0x2100604c328dd0dae1cc0863 0x1081500604c3286f42024e2086d70e4556a181 0x29801a10366af15209770e6000d062 0x210060a1082a85a88dc3180f 0x8401828478e2c3182717adc4b4b74) (l 0x108030508f1c5c413ae8dc3182717a9c9b8917 0x84018c30261946ea3c12710436b8722ab5429981 0x4200c03028 0x14c00c61a376e28f0c0b31 0x33c054018c51860a51bad5418b58d9c4571a6040f861 0x840a803052aa56a981 0x1081500609d061af71a6009900f 0x840a80371a6004181b) (l 0x420540182957eb54c0136 0x4200d6aa0c304894c01321061f41713746a10c98013 0x2102a00c032a9 0x11800a80350aaa0c0ad03decb1f10af4208f15d0594fe490b2136 0x15716604f7a0c658f8857a3c5740d48c237 0x840a80300c6056a01b 0x10815052aa06ea3d 0xc628293021840fa3c18edc442237) (l 0x108150060a430c41660dd4b28af 0x19e55026857013 0x10815006018c0ad4 0x10815006018c0936 0x4205401806 0x2102a00cc0aa9 0x4205401981 0x840a803))
(n (l 0x42054c0aa9 0x840aaa8 0x8414211 0x10815 0x2146e415b8b8d18a8302998166026150936 0x62302644087c 0x4200c82ad526406950a33073164c686f 0x8554806) (l 0x42aa4c0a11 0x2100e8cd6a9af88ae3401a0d 0x8401884 0xd9a0c10a26d5e0c4 0x2100e6bc01b31 0x42aa4c0803 0x42aa4c0a0d 0x35e6cc0105e418609690c4) (l 0x8554981 0x8554803 0xc604041803c4c2bc 0x10aa9 0x210060f506a11 0x4200d069b318a1b48d89a 0x210066040320d 0x2100660403136) (l 0x118042a0c50ae1431370 0x210060f46289a5a0cc11b132 0x198100cb5198062 0x210066040f863 0x630c4d331 0x840183d18a26899236 0x4200cc0806 0x8401807) (l 0x8401a0d 0x10803 0x108c4 0x84c0936 0x21 0x30200c0aa3d 0x6025d11cc424e3c6ca0b27028e13461 0x3236025d11cc5d88496038f6e036505b8a27028ccf20d) (l 0x18100605554b70 0x1760c74768f1b8a0d 0x18100605554c61 0x3022f11e37116ecb0bea37 0x181006055548b5 0x6025068b5 0x18097448411da3c27267542936504e2c17370 0x60401815) (l 0x1081b538ae3164ad4 0x302dc11e808 0x181006dc11e8b5 0x690ab0a1835041c6c61 0x14aa91684a1a289524f09826119142b220d296599078cf461 0x62d09c23b3aa55831211 0x6dc11c80918a690ab21233e28630b8d 0x1b701684e106862424afe30b8d) (l 0x6050048b44124e093a1233d184261c5 0xc1480918a8350835c36a804cf38c142711ac919 0xc148c541a67807c27 0x6736308a101ea1564b8f 0xc0a2390122d09c20d24e841ae20133d185c604c 0x6051b82391684e03220d0c4840cf461 0xc14a0d33ca94d999309a66942119 0x18116829a1300e0b2afc4ab64574af1c538d))
(n (l 0x181006aa5b823d 0x2971e4e06186347664e3099f 0x2d431b8d327184cf0a7 0xe3c628c3476afe3099f 0x1815a82d431a10402e32308a7 0x181006dc09c0b5 0xc148690d60241d23b71aa95c499f 0x6dc09c062) (l 0x524e031a13 0x62f44aa3b33603cc8c2b 0x524e031a3a 0x181006dc1c793816818dc538d 0x6e3d08acd 0x30200d54b70 0x1412a264cd32871aa94b4191 0x32701885ab8d) (l 0xc3120c4047f49023d 0x30521bd0420c71eb051190e10a6395300f 0x1829268b4c079fd 0x30523645e8998c2a9d469b4268d756980f 0x60509c09916918553a373684d16980f 0x3052dc49c0628c07111da0d 0x14a0c26904d96826 0x189501318104a0c5aa2849a2c1826238b9ad2) (l 0x18292700249383a2362d2302a74128310523d 0x30200c35a0c4142c0ce0a188ae359900f 0x60a44ca0c26904c07b33 0x1c788d2e6238fd2b9 0x60a49c09971e8309a4134142c09080f 0x1aa91b229e2091536666d0604d 0x3052aa5b88bd1ba3ac53aa688245504a3c4468309080f 0x1aa9012e2d04c4541809c63935) (l 0x6aa5b886b01229c51b8b882465049b388ae34cda0c14209cc7a01 0xc9c062 0x1810524e031a08 0xc08036e24e0318b5 0x3052dc42d8b4075185ba01c52c6496aa0d 0x30200c9c461 0x3052dc49c0bd0c68245a46047a181061731062388daa7 0x60401b7127018e3023d) (l 0x60a5b886b4760e91e20d 0x30200c5ea3b01e66c30b75 0x19380c62d007827 0x1b8a3b4128f0cd8b1 0x64e56a862 0x60401aa9 0x2933e098ab06b 0xc1480933e8341306b) (l 0x301209d55a3326e31862899 0x30129cccfc6146659c358dd0dc60c2bb8d 0x1814550189b8461 0x60a40499f41a03c3786b 0x18145501890680f 0xa453b700df17d42b87 0x3028aa031370 0xc048a75a867db8c5f) (l 0xc0499f6e2dd50686b 0x605154062 0x4610108f09438b 0xc14a0d0d6024cf80f 0x4e49ba3d 0x9c8638c2191c5a3d 0xc080341a1adb8461 0x9c8db14c2900923b33601857284))
(n (l 0x302dc230008 0xc14aa80c659d0686b6e11800499f 0xc14aa814c2910686b6e1180cf00f 0x618c17a11 0x60401a0d 0xaa03186445cdb22f136 0x182955018d0619f 0x605b8008) (l 0x181006024228b5 0x60401b70 0x2a8478679b8808 0xc0803 0x49ccf3455a875dc602904c6d5ae1b2 0x24e4a1a2c267180a4132b6 0x39273724a0cf3457f6d1ceaad484c714eb9158c2e3014826 0x20c48ed55928186265069d538a6ed08c61) (l 0x45e302a557ed985e2c0 0x9b80623724a16a1cd4165bc8bc60598a955f828 0x1b83fb3871815fa5b0520155b135 0x1b8127334fece19158c0a9d52abf04c0a402ac0 0x26e0aa4311b925030c7589939a82ceb96f8c0e2dad828 0x1b812733cfec079d722b1814838b05223892aa7 0x8310c333c834dda12590d0d5fc61 0x339c98beafdc699d) (l 0x70da8345e828 0x9b819a33c4e1069c3580a9e302a532619014826 0x37055249c9420c 0x46154e050b3c2a3165a052b8d 0x4dc1548624764a0cfc61 0x4dc15486247667e30028 0x9b82a90c48ec9419f 0x37055249d0699e01f18014abe) (l 0xda0d33c19c5a2bf8bee34d9915 0x755249c36ad430657dc5028 0x25521891d461 0x4dc154862 0x26e0aa414127 0x60431a3b0511849c20d 0x70c60a1008a7 0xc0b705528ec14461) (l 0x386305006c9c211 0x1816e0aa51d828 0x630524e230a11 0x41ad0481e04eb541d118 0xc56b8b4813ad501ed648ca0d 0x8ec33aa507403d5f00c 0x302dc11d938 0x218a0509cabf3de09e30b475a88451286f) (l 0xdc09cad5 0x80a0274226cccf06f 0x632be01508828 0x23468cc1386f 0x605b82a9 0x12a80c48ec14461 0x13705501891d828 0x138f46631a30aab25e3640f026) (l 0x41891d8144224dc1386f 0x25501891982918d1846c826 0x4aa03123b0283ac13b8a 0x13705501891dc61 0x12a846717c148c6716e2508826 0x40786c8c4 0x13705501891da11 0x11390da8ce2f8c671236553026))
(n (l 0x26e0aa03123b 0x526257d19828 0x12a80c48e86cb8a 0x200a06cd19a52ce36615a33 0x26e0aa031461 0x4dc154062 0x12a80c68ee30a11 0x8da8050c68ee30a1071e4dc99828) (l 0x123b2660503780e 0xc0b70476e28078c7 0xf23b2660ec5900f 0x302dc11db8a 0x1816e08ee30a33 0x1816e08ee30828 0x6049ca3b54c0a40d865 0x302dc11dc61) (l 0xdc09ca3b8c026c0581b0b484153126 0x302dc11d828 0x12a814c8ec14a0d136180138c7 0x4dc1541a26e91800a0a442209c6306f 0x302dc11da11 0x137055059d1d461 0x6e00143195f262a1630028 0x1483728e9c5829466834370c7) (l 0xc0b70 0x78c229c0aaa72469fc5cb87 0x23086205007c940a354e830c11b4 0x23092700aa9c6281f 0x1b8c6102231c62a0d 0x89e309285aa48c5e38f 0x2108c2aa453939 0x4610c41ac57a0d) (l 0x2700e906004402884280c6 0x1810360a4b7b8e3044d1ae826 0x47718554862 0xc0a3b8c218c9c028 0x6e318504b7451aa58d90b3 0x3028ee30aa9 0x46280 0x31272) (l 0x31180 0x46134 0x31126 0x2211a 0x6bcb3103 0xec688c4 0x610b5 0x620b5) (l 0x62095 0x6206b 0x1acb3183 0x30053 0x31053 0x21035 0x1883783b 0xa829) (l 0xa827 0x14027 0x3044 0xcf0c4 0x22008 0x46008 0x940300b 0x410c))
(n (l 0x4166 0x1008 0x401b 0x310a6 0x22035 0x862a2 0x22266 0x22174) (l 0x6cc8a966 0x8610b 0x2209a 0xec4c88c 0x22043 0x3809270b500d99e02b1805301f 0x230862 0x18cd28020c08c941372550a151700e) (l 0x11849ca3a 0x46155060414826 0x8c2dc402a2304e31dc580f 0x23b3020a413865 0x6336a8ec0100541809d6a127 0x5506781dbe7 0x18cda80544604c32927 0x11d98147802c0d861) (l 0x118554181 0x4615506009300200a6c414826 0x230aa80040a5c583b 0x11d98000405013933 0x118554002 0x230aa8 0x6780f03d41003cff89b 0x461552e3d0409a) (l 0x18c0120414426c309ef 0x8c24e401029 0x461272008d9a11 0x11849c802 0x461272e3c1ea11 0xcd98dd5a07b8bf00f 0x23080371ee19010a211609c5a809 0x230939) (l 0x8c2009c7a1204e29c8c03a 0x4610048f014864 0x1184d9829268299f32d04107b92d026 0x2308024780a56a208 0x8c20a50488f166af051805 0x46100e0a50482611eaf1390b5 0x4e02d80d32628c02239 0x8c20091e029) (l 0x1184038155a864d1b8bd 0x11840123c 0x230802052b50d9864 0x230802052b50d9a08 0x4610040a56a1b3 0x8c2601c68a7 0x9c00247a0a56b08d2321955e208 0x8c200814ad4) (l 0x1184d9a9608a2d5c335d 0x8c2008149b3 0x11b252cd645aa8d 0x23080236419009208 0x8c200814864 0x46114cfa0baa00 0x23080205282013284 0x118414ad54104c01301b3f880560b8f))
(n (l 0x4610040a504026 0x118401029 0x1184011b3 0x1184012d4 0x11c8a55aa17c5c993 0x118401201 0x230802 0x23091804a2d504c27) (l 0x8c20a4d98a7 0x230a087bc28dc3993 0x1184d98a6714805042d4 0x8c28045ab8f40410cff009 0x4610526cd04826 0x1184149b3 0x118504064 0x118414a08) (l 0x8c20a4538b5 0x118414864 0x230829 0x230a08 0x461 0x38e 0x104139052b50010a7 0x8209c86354e8cd94181) (l 0x820c9b8d11c6601d899 0x41064dc6814334678318270062141e80f 0x20816a8f0510035764c80703b08aaf0c7809 0x20816a4e414864 0x4106cc5a8297cccc0cd19e21c8dc0101e550b3139026 0x821061934780a5f333033c804578ab5500edc1844 0x1040b52720a40100f 0x20816a4e414802) (l 0x64509b2a8 0x820d98650207b95e19a33c5f80180f 0x4102d49c829 0x20c272b5814064 0x41889c4d8bc12ed422f137 0x6dc4571a054038090040140da3b12eafd6a980312644bfb75 0xd999388a054378070123743686500406c058975aa6011cb75 0x8205a939) (l 0x1062122700a00d99f 0x20827005403a3c0368ecc0863 0x830942a902a01d1e12741659db745e 0x1b34184a035aa90500091d9271471791c19d 0x1b34184e01401b0c66711c8bc 0x4106cc5a828 0x10606f5520a40123a 0x1041b316a2388a826) (l 0x820d98b50041891c32d 0x1040b50048f0c0a38 0x20816a0091e181 0x20816a0091e238 0x1b305203cc9065 0xd9829472dd407865 0x20816a0091e375 0x2083660a5c690e31d17c07865) (l 0x4106cc5a802 0x2d44d80312a669ba991 0xd98db0066481a0a2 0x4102d51e45e 0x16aaa44d80312a669c6a38 0x2d401be7 0x4102d51e00f 0x820d98b5))
(n (l 0x168b54cd0024784e5ba865 0x16a86d5ac4e432028 0x2d533436c3bc4571a8949c80531239cc10a7 0x4100091e139 0x8ec0793817264c47065 0x5a3713340bd1e00f270679baa38 0x3662d1b881b01e88c9c0b9418670c9065 0x5a4451462e51bb32414dd432028) (l 0xb471a28c5ca3741516432028 0x820d9802 0x1686680180571a1949b191 0x4106cc9c865 0x1b316818cc9065 0x1041b3 0x104139 0x41000852993) (l 0x8200102871ab562f0a6 0x820038152ea06dc60a6 0x20816a00832828 0x82001065052b01b70a2 0x8200106505246621975650a0026c5e 0x41000832829580b562fa01 0x20816a00832b8d 0x1040296602995c826) (l 0x4102d401065 0x29c51c135aa2f227201 0x4102d401028 0x82053ad4 0x20816a00a2f201 0x8205a802 0x8205a828 0x820018a2) (l 0x4102d432ac0 0x1040030ca06829174 0x8205a865 0x1040b5 0x168194318a7 0x82001065 0x820012c0 0x82001333) (l 0x82001028 0x820011b5 0x104002 0x208 0x37013606d42aba 0x3b7071a0a00d938 0x42d432b8d 0x85aac1) (l 0x10b5 0x40551b19d550a9c4b95e 0x702a82e22ad5 0x4e3453065 0x4298138b2366aa0cf136 0x9c68a6 0x9c6865 0xcf8290de4dd19b75) (l 0x10a76e20a554026 0x214e67c13a0c 0x4e35b8939 0x13714244e01419f 0x10646e24a035aa91460a0cf23c 0x4e35b8828 0x13712700a51e19f 0x138d)))
open T8 in private def ml4 : T8 := (n
(n (l 0x2 0x181 0x183 0x19f 0x62 0x23a 0xc4 0x6c) (l 0xda 0x1b8 0x6e2e351e028 0x6e28f09c8b5 0x38d3660a49c026 0x6e2e350623c 0x7808 0x3710c829d600b5) (l 0xdc5c6a0c 0x1b8b8d 0x371 0x2d5 0x1320c 0x99c6939 0x26 0x28) (l 0x2c0 0x212 0 0 0 0 0 0) z z z z)
z
z
z
z
z
z
z)
open T8 in private def multiLits : T8 := n ml0 ml1 ml2 ml3 ml4 z z z


private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 11; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 5
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (32 + x, br)
    else let (x, br) := br.read t 10; (1056 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 6
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 9; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n
(n (l 0xc71b1c6d9bb666d03b40ed97b406d01b3fecffb3f6cfdb3eecfbb656d93b1bec6fb1becf9b3e6cf7b1b6c6db1b6cf5b3cecf3b1aec6bb1aecf1b3c6d91b63ed8db3becefb3b6cedb1a6c69b1a6cebb3aec67b19ed8bb3a6d89b39ece7b396ce5b196c65b196c63b18ec63b38ece3b386ce1b186c61b186c5fb17ec5fb61ed85b 0x664b99266479916643990663f98f663b98e663798d663398c662f98b662b98a66279896623988661f987661b98666179856613984660f983660b9826607981660398065ff97f65fb97e65f797d65f397c65ef97b65eb97a61f6c7db1f6c7bb1eec7bb1e6c79b1e6c77b1dec77b41ed07b416d05b1d6c75b1d6c73b1cec73b1c6 0xf9b766db9b666d79b566d39b466cf9b366cb9b266c79b166c39b066bf9af66bb9ae66b79ad66b39ac66af9ab66ab9aa66a79a966a39a8669f9a7669b9a666979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667799d667399c666f99b666b99a66679996663998665f997665b99666579956653994664f993 0xc676f9db676b9da67679d967639d8675f9d7675b9d667579d567539d4674f9d3674b9d267479d167439d0673f9cf673b9ce67379cd67339cc672f9cb672b9ca67279c967239c8671f9c7671b9c667179c567139c4670f9c3670b9c267079c167039c066ff9bf66fb9be66f79bd66f39bc66ef9bb66eb9ba66e79b966e39b866d 0x3a0067ff9ff67fb9fe67f79fd67f39fc67ef9fb67eb9fa67e79f967e39f867df9f767db9f667d79f567d39f467cf9f367cb9f267c79f167c39f067bf9ef67bb9ee67b79ed67b39ec67af9eb67ab9ea67a79e967a39e8679f9e7679b9e667979e567939e4678f9e3678b9e267879e167839e0677f9df677b9de67779dd67739d 0x256893a24688fa23688ba226887a216883a20687fa1f687ba1e6877a1d6873a1c686fa1b686ba1a6867a196863a18685fa17685ba166857a156853a14684fa13684ba126847a116843a10683fa0f683ba0e6837a0d6833a0c682fa0b682ba0a6827a096823a08681fa07681ba066817a056813a04680fa03680ba026807a0168 0x927a496923a48691fa47691ba466917a456913a44690fa43690ba426907a416903a4068ffa3f68fba3e68f7a3d68f3a3c68efa3b68eba3a68e7a3968e3a3868dfa3768dba3668d7a3568d3a3468cfa3368cba3268c7a3168c3a3068bfa2f68bba2e68b7a2d68b3a2c68afa2b68aba2a68a7a2968a3a28689fa27689ba266897a 0xa6e69b7a6d69b3a6c69afa6b69aba6a69a7a6969a3a68699fa67699ba666997a656993a64698fa63698ba626987a616983a60697fa5f697ba5e6977a5d6973a5c696fa5b696ba5a6967a596963a58695fa57695ba566957a556953a54694fa53694ba526947a516943a50693fa4f693ba4e6937a4d6933a4c692fa4b692ba4a6) (l 0x6a4ba926a47a916a43a906a3fa8f6a3ba8e6a37a8d6a33a8c6a2fa8b6a2ba8a6a27a896a23a886a1fa876a1ba866a17a856a13a846a0fa836a0ba826a07a816a03a8069ffa7f69fba7e69f7a7d69f3a7c69efa7b69eba7a69e7a7969e3a7869dfa7769dba7669d7a7569d3a7469cfa7369cba7269c7a7169c3a7069bfa6f69bb 0xdbfb6f6dbbb456d15b44ed13b6e6c89b226c89b6dedb5b426db3b6c6dafb446d11b6b6d0fb21ec87b21ed0db436c85b216c85b42ed0bb20ec83b20ec81b6aec7fb6a6da7b696da3b686d9fb426c7fb676ea06a7fa9f6a7ba9e6a77a9d6a73a9c6a6fa9b6a6ba9a6a67a996a63a986a5fa976a5ba966a57a956a53a946a4fa93 0xc334349540588746ba2c74824440a7a8391577995e857a55e550c0fb06c0a8ac32195c08b9285062821ab48f0d504771582c360b6ab60450770a0683bcaab9a907d41887471d20185d586046aab29b422b9ae4a1a360453784804000504855af5035c83ea0072b5ca0fa844ad5ab64adaab6cadbace6a0f0920004901402152 0xd031caa551d77c95f15a0d43602c030931181b800879916cc31045f56311e20c81300a0c44d840dc36b0e28d8618c421c53315045211400f30410ca2f29240d8b61af492083520bf110503094da128270b71240006d55b656e95bb59dd54454206c476988098b957d1d42cb61862e8b1d2d0d2550109c8ba10a227d83604c55b 0x9c0c04da7d82fac7ab022faa72282b10a89904280a5afca41f4646a9b6a702b8ca672e049c1483ea150f20fea2b2c3916063be0a85a883e40f905f88a80515beaa57c95f35077def50180405305ec0038cb1e18a558080191b1544a8baa4d25c01402650854040c5112b6082c5070620040180924955050050c10b7124106080 0x2ae067afcb5172bfedb2a65d7eb78a039216a932930e7904e0608f51369f66045f5450515d4e58878c904280a5afca41f4646a9b6a702b8cbe2aac08c2f66430de3946185206a690a0c16000c66e58f934c5989940a04cab869281a82834858a0002f57015c157095c3571140c7f4bf0d05aa85abc68bdbe8ae0d930e66af958 0xe5475e86564b71bdb240628fd04eb12a8a4ea89b18adb0417a934a69511033f4823360727d55f45ab14987a7d682570ed3277315cd57396a653cd5d0574d5d45a9d44e06026d3ec8f50bea282b10e8e70533957e55f55c4522d4e057c15c65a8f8622e03d045dd0eae1ab88b421444fb06c0aca45f30cd0d2f5621d19bab51b2 0xc00b980c8131d257d963e38ea7915b509369a400c790aa4e175c04920506cd2dc491432b8aae32be0a2b79066da855de6892070f8c275515754379315c8082f52694d4a122840a317c754309a414022124bc90281cc2959052d2ea2a90105eb3ba8385151baaa46368120600800c78db850004df9240a0d9a5b892083340c726) (l 0x64088a0279547d400d4c734a76670a20dd853e95db5a91473a2d5d9526909485e60c4702a0051a3f01508e02c1c072b0b1cdf453004456a122270203531c2751060d1700503e55da5a255d756d1556b572ce8a24a8b151c0a80b04e2469d73ac014f250747e55537e08d0df4e700400840a155d355c07b2de898e106eba89098 0x6a9c8aae58d940426c4116885ad08f146471ad29a71e2540d4485ea8dc20d94020468d01a0407e04675eca424040147989181b8248110645647e8fe0040cea82bbfcf2d1c4a9358c94147586dd5ea8506a6518386d9610d30b92d38015f879488c64e1d50241be9261b8408fe290509152f36aaa56141a99461d1023faa32fd0 0x4d47505abcca1da8a4edd2d380d02826c42545c532af3ad68a4339de759ad64a231fc008516e55eea43432fc08d66e1315a70ea95a0395008062d3002231bac2ea1c30a070a8d09f463067086980d169c0eb44a8a4e9b1055a595e450394a2bc4b582870f3513ea3f407a5d1200385ea8c566f201236c02092b39de74aabc6b5 0xbdcb5e2e9849113913e0af72d74bd8304830c8141f05ae55f848c9b640e006936ed5f48421b47e18404c449022028190fd1fc0080412e4592080a02209691a6106c1698b4c65e8539151cb5a2880b4eabd4a39d36af4ac84f3d48a91c3f00e143a59cb00846b0188063b5be511dc47348883a5f395f0aa2552118c469a608deb 0xf2a39d54afc2974060c5124484805bc4e7023b0d492028b2bd40b90183144915b0a43a115c30aa9898b54abeca722334c548af92c4c4ca630381bc847573923a3ffc346a07381402002c4986e14686bb53913e4b50abdea1b11257cd4a6488b0a284852524c0f811c46b22dda5b95b0043a2a61b1f25149d115a915f15039502 0x755a85a7569e5881490e8855bd52a2824aea504958601a9a64a6a2ca91aa26a4dd4048606416d5a650992429117d0445b010ac98221f5241afb447f484a04019bb4c8ac8f623d4a0409b91ca1b0662e529ec877abfaa292d5eafe28e756abf6a1c09f4631a48ac830a008a62982060dc23061b094e441b1fa5ad08ca89eb562b 0x237cafd4fb0775c0c9550d8b6000498ad31cad3b595947d5051400058a520b9441a75271494afc42dab40b24a135272ae8146544c425d48e5224524970c33aa4e2929344ad02c9284d553328ca24aa27a9092639503424798252458a660c0b08e13a16092144d447aa6c183c5b501125750149c2413484aa0aa41850a6d69c51 0x4804008f40b02828dc0406804854cb31acc4aa5a25186452c05e2ba40082e288927d262080191c6f118dfa0112009654d92daa56b5c0655ab54040e4c2ad828cc2851ec041222ba00641864218141d2004169405bf4293d155624b4100322ec71bc9454d92caa52b5c06350997d65e56b9493696d415587092e4785e25d5f0c3) (l 0x49bc1393808e2237664a9102556e85ac149bf090128d1cc8a5531d7c300d73bf9064218641662ff9108ea906140d055cb57a88d62af9cd4a682cd8ac9735a910059192b772d4dc29a27aa09e52fd592e685110102804748021b26254c9426685b916dc530d6665110080345d0aea06a53015d40002fd554368806312aff24614 0xca03382b04b010ac5a814963a0d59222800b3d6e5c559bd4a24ff19b502853261525392864c042a15ca5e4b5b2892a6d504d00865d6aa3b2b82a94344a750c84307557014453954e96ec509019b971326948876833962c59bd6eb500c88150a662de2a6529107504b28000103d2460dc33d49364d81b26954d9732c6e0589352 0x7c296424bccbaf5441f1f147f5b45622526fed65b4d6215261e235891456f50d41d70bd4067378e5167500555a5af547e572575c050121ad0a34192964a3eab90a1b1435af95c2572d4f7b24dc9b5801282b4b7091f082bc41e926f55c1527a939128c4da8f0b1ea9054d65741ac09606c1b124a808abad44aaa2ba09997b448 0x2c44b692c40a20fddca08a0497602195c444d20298302d58f92389d96f44067b94638b802807aa9d000135824823631af02e5098053d44581c3429b0c06efa8760638e534a1060d1700502578124483064a1b2d25f4d019e47f03377da0205022480316e24820d8e4f58a64ab2040003d2ad2f342bf072b6d154ec317102deab 0xf2a0ea81c0d963a8dcb17f9c4a755ac98224555c806092156ac51243f41788c09201808942352993aa84ebd818e13aaed51ceb4196e0201c6085314aaa122d265d1bb4b700424c0580a02550994a64eaa13af96bb07506384eabb54da12434ebc196e2100e2758a5c5fe142852b5f286c475c0cfa9f9b448cddeab7c2daeb6a 0x696e24820c1155f29d091d7bfd1460920308c0f3008d82031044ac500c2303700b282eaba01a5bcc365d8a722b1d6ed5ad039916f3aa830a3ca832a6e0230112aa848a262a4dbb4212514daa0585d002066a06263812a82c4980dad78108132a759b414b5d1e5a3855e7762916f3aa88cc21a618e038b698a4e722bb54cb739d 0xb414b385026ba1a3ae072d2588162ffbb540cf52b7e025a6f10442480aa81839d1e720a1cc795be511cc4770e8b222be179cadc5c49e3ad380d0280eaab4f8b80554461ce879508165557e04b313e8380eebd50de4c5663312395bf03a5042a0d02038de0aaa859158a4feaa038b4fc5ff202b1d417505140c1040a128a53536 0x8945c2d3ea4a090933b6036a0b1261b805941050456bc0844eb0d8398a9eba27550715b0406a9b439d0a59c28795ee15a0020eea062079675590075291540e503d7b603aa9b2f75b5162255a7eec539158eab701c484b08074b4e5553a907c498121495097db3d64a620515bb4b73b0020b22a822b5e042275daea1b2fa42a79) (l 0x2ed804ad643891242ad418608628923b0236e3209e4fd18e694ecce1441a04e052ae89d565550314360e76a2c44a8eb8f2b22a98c9d540c56e2910ad927383a2f6cd380ca834ed85e04a48205e60c4702a11a054a80be26fc24151508e02c39c0b1d744eaa15a81e80a31c12557cb3b29c089d48ebb88bb03748830a17bad688 0x6ba9b1f2aa92ed7d236829720a1e571301d47757e1d50de4c578900e57e08d00f50c8101c6f2c16404042ca491655a7c0e5a8b112da4b102c5ff7fa04901846079804051a811806808cd8fd400a11876c05940951ced45889413f5d11f2ceab2aa84424825a05007ab4c1250314360e76a2c44a29392dc73ad38a9763a816ade 0x13f09a1495e020182c18a09201540ad8a03caa181244a01744bf29c84207c4eb37d7041d4a4552d54de50d8067c62acd66d00645fe0021755b8a6a23ec9224826fc287a69b3441a56b0aac2cafc04b4de20884900c02aa799cea40563a80cb20a1cc7951d16dc5d3989028010ab4f81ab6eaa92bb627583804941455b81d0115 0x6c572164c5b8543b571547f5620502f465f2544271cd5475400570d44f40007d552b1352b6b89283c0015474d8a1a792400057aab6bd1cdab29a20cb5586bee8d30005aca3574408373551cf74b409ed9534dce5475e425261dbd53b2c5fe00a824b0c515bed05243a4358214125a1af2ad5ab8a836325b14049488a0329b4f2 0x99eaab8a2ff6d09c018213024e3d952b9d7ed247966d54fbdc5b74126a94ab5806c3714de59551b8265850136b000067b296e78c91cff211b4248296dba94a808106357553204f80a34dce5c01655a56a982c80b0b29d688e59204c749c91db2796dac4d5ec2051553cd6f82caa59c1f06105cf5d39aa2189e9d01488986b996 0xe0ae72e00aab6cab4c164058556165f5d124b8628437eb5f14f4e1285c1357b09cd510c7b5ef0e0a930d732cd8ae4adc4a1dab8aa3fae068925a10183a37117239517789590faaadacdab72a892b81a2494a658614a4dfae24b81ba09b15c959316e25ef0003e4504e6ac84b7d2a39f6cab9ca8eb930f8122bd40601066b2658 0x40f9ed67a5619e5456f59bdd436f01fe7657cdce5246dc554cbb995c9bc49437bab1834f95d032b05448a91ea5320c0fb14a457ae0aa57447a860a1182296123ca041077f127d5c64e826d59354a54d42574482caa8a4570aeb00d92aa2d965740f00820ee47ad08249d185c49041b9aac512b5473f115aaf849fc0503b650ad 0xb7c880fbf16ef58bfcd0488f2a0aa24faac49881a2083a90dc900582e0eab85c806419bc0a192f1cf0a720ea5db01a5b8a5e0745ab019afa2b06525a17080bda6b3aac6aaa2ace6582d701fd646342a020b451e87521b8ff01037cabe5475c0320cde050d910ec95729480f71d57ebab2ef55a7cec41cdd5ad5674eebee2bd54) (l 0x6fa5220019b0a6d64d355bd21b56a0ba278920a35220b455b80324445ff02582d14758220de50d8a2e2c966fa808aa82201006c5156a5e328937c85140c0ea40228a5541402201006c5154081042d145141b1b45dd1d412ad526aaf864dfdf8a657ba40f8280440200d93aaa8ab52071e37481f0500880401b27555156a40e58 0x4b602ad3f8a3c32c541a26c26db581b8a6eaab6ab42eac378823eabc600aceea196dea2014830a15ea881ead6dc28feae52d80b21c76830384864847b57054af5b8d44b574136af6872d64d5295494145138c50aa3141282a962ff2c54ea4220de52d94a5a4e21b6ae6ae18ac973d2a39e6ea98df6a196dea5a5e0ac449aeb41 0x220101a0911e54365aca76290d4558dd54a561bf151fb5999567b59e9436f70964f46eaa436029276a04d258a418504cba2024aaf56be51cb1fd432efa5bed7865956e28e8b2332582dc937c41d680a193b221d92a402ddeb17f84ceeae29b0361d89c7521c64b5733e7f1b2a8aaa52b0a3f732acf2b3dad7eb6b286dee6ab9 0x56f75be96d35b0148157314a34c615041308759a97085f9b94d90c96008609e9f3b05480572d492c303ec192172ecaf512d55b59b57b45cab252aee94d0d8a1ba907eea4b1685a4db564b486cec5f2e6acf4b7dac868e7902b056224d75a0a1977d28380106200c010018040063ac4fbcb450006aa937e4916e24820e4455414 0x6890506914e8542344706fa1780204a4290ca020b1029a010d60180bc3d83732318bc72e7f52993e29be84b4020544460d23288e1fa058149047d7072e7e52993dab545452ac0681925a4562b20f811602096c352115cf595d42c49e86e00c9a8e35a896c2034390e42f7d3869a2c0a160289496bde4ff01a4259dc8b2ec15be 0x6c096d102a412cba8041a238ac385471f16c6612815491dbb5848a41554b8aac61281548d1044b6854445380d60c5420698c15256106e54ea317b358344697b2c6082079596d0a88a84a92b0837027e2539753ab88ff0ac2d6e652cb07ee7f5aa17160506d545c5bab1fadf0a5d2a6c53d5d2484abfaaf646922a1cba054b21c 0x83c2a24aa29432f0f52516d45b494935779538368a452c88af844e75f28c639f68d3ce4e6dd8c27188650154d48cb69be6a9cceac905c10eb72ac8ea590c67c6aed52c8e4a97d4e5aa88a84beb0a52f29692a6bc3b188d03c50981003201cb8164255190acbf34795c09559ce4343977ba2a5372aac7c4852df3f29562c8f138 0xef558ad66a2b7da8b69a825e4eb2b5b9aa4a2937f852d4cb862e1aa1b792aaf12bbeb6aad16af9965d089cb2a28301493b0bd709157595283988f0572d2f8bb13561bc7291381b862a9e4a78aa50aa14c552c048aaa7e9d2a85470943063cf098aa48b122b58f1ca9c4731940388bca9505724795adcc5a104d10614132c72e8) (l 0x168f649a8ea598900c0c843156551c5fe8562ba6a8aaa5ed4e20f837903329426146911bb3b5488172a492b25d64aa9f9e8a29d8c8cb8f28c58ae9aa2aa97b53883e0de61089b50681601b4292471f22eb89d0b0034f79097eab1aa449ca803ccb415dcb52332942614492a78bd40d20737702aa7e4c3c88981282a41850b494 0xd496aad2abeae02ad8a92d86f72185020c1a7c8ab366d56460a6652ca7322a8de48ac6c4c6b63375553f72d565c207fb5e14a4e57f9a9b68aa3793254dad733499961cd930f221415b516d35165196e61e1a87c0b0bb33d1a1c8600aaf4abc29bc179593618b08477294698c1e09fe034b08371ca49a89de415f140986b82d2e 0x40b4adc50103d0187ca85e0dc89390d51a64600896d75c1e8292f950581b912721aa38a9de0d0e4354b08ab054729877ab4d4366b420d1d71987b0a1453a2a108c05500816918ab6e29be8042341cb279882c0f5f0d1d7ab15d0260400c80722ffc582e0285d0b252b8df452d64b59ae06b812d62b73ac92ba1825f74aa6c71 0x15902a29aa36caab01a14964dcc3a4881655a6b252a3ae630235e1061415371bed322b9a959220fd5a700553a45595a3634acfab4118a2d6720d214932a901f56829c08c50080aa74892533cd41c138614fab541116a8f2b813aa6c7d846fd1ec3194040c5e070c5554113c81a0c8b095c09d59008e1d260cac8004f8b225544 0x47566b9290a4a494e80182272f2bb2a632924ae6275d5cb478aa503b9136cdc28340127187a2494c7534fc48645ff5330204d282a4185056b4cb735688092ad25b4d472c9450cb88bc3d710507148b5c284fa3b958c16d04fd593ddf324e0462904bdb2c661c85c48d052ee7592550170d072298cad385b4db29dc81a0886839 0x194d3524ed51539711c59469dc6b2316e1a4bdf0665151b131a9bd4f05000340a8599d009e8a440c253cd71850d928aabcaa7aad5b6405c3c54100843c14f256a990a93ece6a220ea267593d4ec5c8c0012ab87ab5cd68b710603c0195192825f81753325b81f14353d95c471084113accd50016109a69287b05d534eb55b556 0x868158a63acce8881f0a000f35ae98ea825eb1aac8ba1b04b882d0b19d4c4324c29786d56263ea5382ce6a18fa0bac30ca06ad98f8552d4f1451a535786c60d35746df1f9287b2bd504bd27bd0c0046692d8caa82bbe68eba02f58281000b9454849fe31940333570e5fa14c8806547e02b5e109392fd284e7d0b6321ec9f3a3 0x95d152794067051a06232850901883a193caeb0655bc1505711058170c5ef52697285110f02bd8bf97372caca32a8ccaf3ae02a21bc8a4f2f8460966f5193952c6ab22908498552183c0656dc21311450706c00d8259bd4855053f5505c473111033a9c83f68eb940a097be77c2802b77ab8df5d27253cd5d152794c559690b2) (l 0x498e3ad23b7240c2579541845627c9707534566847c006142c4cf17ea2104e400adda68569665afba9c47b816e957bd58817cbd1942caa280c77565547faeb00d880a844a0180aa5e2c003f954a54402250b855a3217dd4a92d2eb8923c92a82516124a1ec3454ca5cd950053f54be17ebaa0672859b965659c94f357454339c 0xbc1dd0a83bbf0b322ba567952b503c73d40a10a2235a05ea4109c0a29fe618bd05590081041780ba46bca452496c20dc3516e856895095b2150577cd8d5ae190771290bc1b850339cbc3d0bc2156fcc6293c14502e8e65610a34080dc5120e398a8a7632bb00b80810152878441109d94fb51b54d6551000602ea84094f752cd 0xfe2e54b94a865892aa5538f0850456847465eaabeb5cf2158269ca49209c1c6a6f2c941b8223435ae58bb5ef1010be51b066294c81c5252149606b0c3d6af82bdcb6a2a50740522b056785c3570e500054add4bb3253ec86facfcb7dafb10102811041456149567b595ca935d9ae3899f9e56d3fad115cfaa7029bebd93665f8 0x12604815d6bc02c1086536824cc4d088310eeae0a83fdb05175dd704599970859a566a5b3971f507eca654eb6828386b8262a507c954f55f1ef5c30a7aaf8f92d08309528144d81af8b53bfbc2485c7e55fd510c125c014ab57c571252bd4a645faa949a8010017995ea59553a042d4925d600a286c00d0d509431532e8805ca 0x8010231d0451f6d44a86d126146c2806251216514d9a5b9632443beb85a915e212bae91915e8a2e1095d34a2b0952208afb3d451f22ba255920490580d52b692e8825ef9965af2a1ddafcb852c6735acd8a0730659a172257482803e08804197a8385503130c58f280d843d893024084c4d48c8c4283e0e1540c4c3163ca027b 0x5412f910b3a9dea41806190f410c3217dae18b7c2974b02aa30b34a6b8d305d5c3ad26e5ac16f640408ce7f80a3cc48c04409ea533145f1639964b87ad5cbad05e2482095906e1c4b3828bcb5db00ba77e4ab4d53a315921092b615284daaabe2f4825f7f28881c7ccb2e6c5c2566b52c170d59b970858c119842cd4a0b12608 0xb7f2beca3702c236a8e2984ae8a6300da2981631549d1c340cab45df2befa02986adf4a292eb85ca9dead852ed6065d117a40609e8695098c62ac5298960b85711f6c6a0b26a69934a20176c098d114040654627a19934a29181a451a630e606804ca9164856baa500914ec52e17f30d54385b015d1c47ac56d957ccb2ef953c 0x75c92d0345b166a5efa6cb6281400a6872180cb3aab0aac52e22b6f2a5761af9337c197aae23892ab65feb7ccb2efd527595adf8504bc8433a217f297eb7fac14b06ae00b4631c1e686d529398c15681a14c6cb4b0e3a90d924e8ac4a8b28e656cb06921812a10d8e5b54aefb580e5a53604aa5006877a92f69b343183e88416))
(n (l 0x57490c5858b7368a84a15eb45b17163140a0582430194a5e9d558a5b79435f15d3545557883883e26c44b1ca0d83d1612d32ebc615d3545551c41f04b0032a14646e03468b1484bd83aa9b34311395257677ab7166a4673f8808ecf442f20a02b7e6ab68ae70b89dbca293e6ea123368a816b35a07514ac9d00d4e1a68b11149 0xa06f61979da894c592f0279862f8815d3546c0aaa388e9a2203e0de4da8e853d576c094c592f0279862f8815d3545551c41f04b003f182509e1b0be230c53d8370451e5339fed47823d15bca09fa15cc096c562814037bd2b0b14e40f86a986a7e9ef24054a85bf11602f56de554fedc5cdd74950dbdac0bc3d83711e527791f 0x9b951c00cf55af38a6447592c0cb7e22c05eaaa7fa4aa405612ae8a822ea4ddc8cfad03491029925b65b143d54b014cd2180cb3aace8ac52e22b7ea86bf8ba65568e1e8a5271568f340d28c365a746bd6b2529937a3c576c1608955d25431f019b91cebc197ab7eab88e2ca30f555d601b11c5479644bd50908141353025b158 0x24600837d234d6812dd7420c82c200340a05303e510551d70398b2cf0ba1e30b17fddcb5caff5dc2b712be76aae62a052825e9b1b2f585c5d5c7521dc0b3cacf4ac4ab1cb9928ce08b41ab06596ac226ed574903ac4e28a8014c056704e5aa3126201111d058301788206e1c82a53540694a61deb005cbd6b750e05bae2e9955 0xa4900e9002198a8f0bb5114e1853eae4349c2f74ead976adca2a5125c012bd60553a406148a733151e08ba8b0e58b3ee42967a2fc290176fd1ec010317a3c0e1392f3537ebaa178148c566f229877a169008357c661ec285634055150aac0b495f73d162cad0100260340a019b89e8a021c6fcc1718585a8382919ae0cc3d865 0x35e0e4a55244106100260500398b2cf0a8eb94cd8c2c5fec91ac04414d1ec191202be63314d00f4c653a4470012c8170a0205a40cae16a13f165c28b48195011232704e5a96d51893175c88e82c5241605e2081b8720a94d501d5299812a3aea77eb4c58418340a019dee9b9521a9cd270ad15ef176a53a16b276c1658ab0690 0xd18c572b220a64f0a9635a23aea98be88329b81a0b80a0eaa2ed4a7e29dbf05972fc28aa572a0f211c204fab18082bb36c566f227d4e8ac607b7f7aafdb1a47aa29b8ba52ed4b1504148a71a1a97872c5998ae2cb3c2a04e1c0bb5c204faea9630de55f73af62d2357ed33187a2dfaa29382abaf2d32a81002862cb3c2b8de1a 0x8b8a996ed9000188b8dac8605acf8ac7ae2caf9dc6b607580d460b652e172c57487baae549cebe54889dbbaffaf845c298c04951a55856558c055138c5475583d9024b460b652e148a714e8c1ec8b352d94a8ef89170b56272cf304d551fb4e7852e545270d0380a86c6d2381c94b258e22b72c548c0600243812b88e591c941) (l 0x5696e1213909a806b04aa50fcd186b93aa5b78fa850bac2db6b116942b2539176e154df922f926253d9072a2a7b685780d8307b540b8e6a7593a84295b0240a8d2e7aa2208c50dbff1454b084c711b44eb74b14b94d426bd1d10ecdd2c6ac8c5409db2e431f145cf2207aa800c595f32cbd3d444246a06a876aa6a0fed46a301 0x9211047d4ed584b0eb4cb086db55246e430a571754a15929c8bb716e52f926172594dbb4213641cca1709f67353ac9b0240a8d2955dfa2705746c437017c3854e65595ca963682965573bf7fa2776cab429680b89c84d40358255286b0bf9aac9432ebf530d656593ae203e547c5c7d4285073cdaec162f9faa3997db5003f4 0x57ee8f85613084c7109c019f3afa56b5ff0a66449dafea0fa3e0030ba92ee8cad83de415a478a82c8f45af188a75d7ee842157c2700663abe944da2adb63463e66403b301f5fb260bdc90bae12a69a0ef602a38e6d680ae4aa2ca54df625475f55564c2e5c714357c75761526d00c059610a12042815d682f124502ae92c58d6 0x945df8ba68940601ca80a80032d643049683565964849c83160d531d6c463ad158d2412fbb0f8f944fd94cb0d8d5f05102c06105c8656bf585172e58214437f94cb53e563abfb4262d1086544e17cfe9075d941b07629a8298902d7ea000c95c5d342b8e2fdd6b5e2297f5018ada18bc0d5a20b986c8657f956173aebc0578c4 0xaf15295ff14d2bc62f0271e21b02505ed4f15242ae8a6af0e3305d495584949c00c9412506dd4962f06c096a91011001a0be69a39fa5642217560171e595605294a80b511007286cba42a39f627065d90b62a839e09aa0ddabac2e18a8eb9ca4b8df17fff5be6c1965b2618ae3ea097cfeb902c8c2a0921464648820c821243e 0x75c095b6b4a051349083d6e452b1030a22d20548d5281daadbaedcd904b3ff472a2656c662f865affcac5e2f90f39deae6a759610b0a2eb0a757c041117bad0cb98ac02b3f2c38b270330581710484194be9c20b0e2c2eb98a8870a299cb3f29668fb5f6ab15a505f6a1304964bb959c616ae24a9fea3714f553e14fe599d110 0x3ec6014a64fb0e059d503eac76c3d6049da0603e12a9e0ca42b86149773f94ae60014301f0b822ff52dea0404d507d20ef72aeb6a56f4458c2b045e825bd7c80c08fd52b5ac6e999094b30040fd524b42b3f949773994f8599d000c4412950dbec35ff107f60fde18b19c2ca71a38e24ab15758554dce72850d5f0d5bb56ec54 0x2a93aa38e530441102156c252554fe586140042586ca197f27e20814a03896504941cd53b26c15daa46a4412d5c592aa84a1689786e8279e21d340168560f1284a09b756c04b08825aa83b806223c60943c12f6a9209c200a73aa0aa7b06e3f831001a0ae972e95dd6b19c2ca71c38a1b7e90a1da832800538170545320c163f) (l 0x91a86de170e250811f895d4e6a9d925aa972a40b282ed554dcca58082221058716f75b0968652557305cc544385148a58054ce59f94545078c50922f6b64321590949f2a7b06e0884b552e518b0ed4065b817e43aebd540d4c9500119c860aad08b432b32a012c45ed0760aea2992949765628172886070e2804b11709657725 0xfca4bba38a732d92cec25796e49e97903f54f752a94f2a785bb27744f0306b5becd8d18fb23a784552dd98f27744f0306b5becd8cf5514be6644f1f602c90ac977d980fafd9305c670dac34b61aa0ef862a38e6d68229c79428b29537c3551d7d615930c571f50d5c44c36ad7645f1b917f351165315d5f17b40b03b03916764 0x20c109ac22b9a2998b2b2e0f0c5471d235b09495586173150494003509e16f0dd9e52cbea381381c30be52cb6dd8c12cf090ac084a42d56cc41de8806c00d5738715d95b826d40ca2a94f2a784e13d95dbb3d3a113ba0c1f3ae8f5aff8457f1276c02b04b6534daa844eeb707f08afe2bd95f5fb2b279da060553c1948570c29 0x6ddeb75b4d26528d7d68531cd58365a08a81a800339725590c155a116865a0d5995f29fda0058b063896188396be4de8a629ea207859401b3297bc05c84161c5b096185cc560b510e0159554ce5005bca7783893b48e54822a06b8628e41ca134402e6070e2f94005bfb5de03acb06b28360ef5b31b1d4007465b10597c52471 0x967fa803c7c21d5831406020a972ec4d0b045700491ae1cb8ba82ca210faca686ac52d27b335491b82b84d5e1b915616a1a5cd17ae1337c180033d49ad53f6b54bc51596c00e5d74405dc6fda1432e22f4c5d354125cad62ff34d4345c8949bf0715f304b2cb0c548b5011e9150503122a80f2c5829a248d6006fb5f62020502 0x2915ceb4f2e68a1cac3eb2730b5210522ce161a5365617534568152110d2b06a00f65581aae829f529501ca2201a5b2170048eb85c87d4160860faf6d0843c95e3b62166b382bd25faab338b0eb4b80079297c68b261caee1390fa81eb0aaa5033d4a4599ae20415488202a4429abe66aba084d6e7586969e5cd14000e5aa7f6 0x6baf28e5a3afb42c45e98ba6a814a20a99abadac26bf9750ad12b52ae68b0bac08a68ae34a58b6ccc7818002e3e16a650614065165200be406047ba82ea7ea009800622142aa58b512830bfe201d40854c5739518b0f940958ce19538f2b5473ef05c3d412f0294ef5882ddca8ebdc6a1b7c904a1092818a0c22b1161c05aba0 0x8a5153d31b256f3f53bd5dca0df94cb1d6ef5bc1412f06151d7d11cccb5ca1687565d68957f574058eba10712a5ca91abb494000a948839587d7385b9d61b5ccd44385d4d15a05401e76d4769f642ca0ca38d403529960aacde0c0dcba02a573006a180fb5c117fa972502028283eb1f483bba0ba169f529566ea0129c602ae5) (l 0x231cbb8d6b4510b63a8a2f782b38a0c2ddcb9fae40952c12fc6565e45405144100c4bc9fe7585c8a8fae4060c51245ea84c4ab1f45151c2254081d15322ba9d4594c935a0bc4900c0040a0aa8370441a0041a72828131230328ab2c26b41789206e104460042818bd90cea040147988ca23011192296712c5156853bee358ce 0x9781c65d43bbc9168658bfc7332d558365eccb942c87772d14b44ab38ba0288b4965b06410221dcb0809685b56301f50d08c00c0faa79aa3f9976735a645753ab245453540884105c4322c20dc7700232148c00c1240880a151426200d882daa08ab8a2f8b3cdc47bb542c14c0884115044f21154643a41b80200223003183db 0x616b4510acba825fb397a838c20db20e8212514b72441b1f69d8eb631d2147ce825816d4090950da63a92659eced21404539fc9921be9b648102408432893313422025b20b7f167714c1157205c2a978ca8eea58f5780581204224cc4d194da00e1540c473967ca0029883d822062fbcfc4a65c6a8ebd8eb78283f79fa830a0 0x38106cfe47052b0302c90c40f6cbac500ca30031432e4ab43aa04713c3a67eacba830a8eb80aa67f2648fe0a604409c111541411b6e90640080087b06e0887e10330414018460313e40952f195c1096c0c7e68c0ca6d04200832452ce258a279c59b99042480c00c64ab43aa08dc713c4414c18beef5475ec75bc16e358cf3f5 0xda250472d0646bd6655814064002201eaf8400f80321d4541c542831a35d633b4d6030e9728504bc05dc59000065ca2233fd7832c909390b2c2ea68a82cb381c2e4ca85af84130031535261e63202140006a292cc8085122262a83ab2041806022104c2025a4696303423065d71956dfd614a9769b208108318a2305c8280b14 0x15de5fd784a809e0232c69a42c4a85aa1ca32200fc32196002a064c5d4d9589171a513913afd096055a146c1f4a6a20c52389729085893bcab550958896a65098007d2da5964c2721d589d73e51935d4844f89de212b112e78a4265601dbba8097cccb850f172a55a5cb75d895e55b5d6d8509968b1eff6873e5fd910d5d993 0xc3c02bd520160ac1b2c04ff38da0d8fb816f3da946345980b604f81c261992f98c816e294e9ab0329b2b9b2838c889e08e4005d57c2007dd910a640d9163e568ede540d5438216eacacb232965c121705de832a49953454416d1e085395a86afadb8a260fe498aca856032da3cc640cad426556b882120a82db19125890084cc 0x62b0908cea0d511080b2a54d0400c8960fa5c8a910100c0280260056098f2d8c88ff5e61dd48c2809caf2807e1926430c80642b071aed2a93922c5cb3ea0e969b01cb4bb665394a942147c1665b498e63ac828750162041990d0f38b22c9059b2e4a740161746d500ca82396813c0081199ea87c3989105602001ad555416c81) (l 0x8ff41303238de340b363a002f154af151e1baa122b237940222eb29295018ba44958290383be8de51592265a71bc417cb46189e5252a2065a0010647f645f565411cb409e28acb3e37945652999dfbe32e5b996e752d93c0f0cc8064f388eba25ee2a31a2cf26539d72758c57555d7950a36801027f3b5ce5405bb4fbcc5c6bb 0x5260d3e6320566851dd4c39328003a173f518b7716bcadea883774aee6a59813e83b937fb72ad2ee20330642d98de53d5244ee085296bc5ba1591beb91a1a15abd39a5c5694d42ce9664912d56b482aa2d5886064c9551d7b9d6e2f7257710c68b3db15a75f519d41cbaeaec0a53ab28c80da9d6a32708154de535177c524015 0x2ac4a57aa30b28a9cc310112294080b0ea6488982f6b312cb03986b0c464897d5260472e9539c89717b9a8c68b3d0d469403b400b59809fb50121c319900dcf024138973f5d5960f541dcc75755a16083bc461651543d608286a3072c1eadba9305958d5685ef8030ea2c8a4c3cc640acc28f000742e74a5b754f8413003164 0x57ab5f2a4473d15aac41e2140009f2b6051148e6f42fd4627ba15f5518bb9d4b660198200644c13ea5a5046ae85381696232a9737c2b6ab3219969008e33810032149983a84c3295475c6396d65955ed405e041233a3183d7565d5d486581ac3816d65285a12faa04316ec82a80fcb529cc6d94808e5add0413954f56615778b 0x21b131a5196c1577813ab00a2f2ff5910d0be9d999010a00018b1714aa4f9aa683bddea62313a30a9329cc06feade0a0cfe5ea01dbba8545bc96f15df14635b4aa3ae52036c304884a13cb5fbe043122db85f456a73d006e7a2b50200796bb36fe002b65ae16af502596259e295a81e39e90a0004fd5b028aa4737a23ebd9000 0x619010a000cfd50778d55a41a2b98a86ae01dbba91d70164c555d0d6c557f548e6eeaa32bbc8914f1552977a310a043b20cca84996445191170d6cf0408b7ea30d9602a4aab0b6582404e42bb63897f0f7e0c08a44216a004233149c535b54980006d0b527799010a1f4ddd430005c1aae3c36b929d90b1600b94b527fa764a2 0xf2efab7b28046dd598aac3b21b5cfc80c20cd2d458520139200b246188c962f5af9912d8bdf14ee5b38bcaef0b1a2c80aef23c5afd755510cf25bcd5e224ea503936114535b9498000779902f15de14307a08dd4b84782db4ced0302a6e593480b6727c4ef12258f142443221284f10b549146a4319b04a54865a01078d7152 0x10a80ed4808564592014018cdd74f52e90086b8bd008ebe14a00c7be16452d044b85e715a314a7400655612a0058e508856a7852784885ca23809fef8968225c254bcfd6420e0079048a7f45b2060320040d48e60ac490303291324018d48a2080627f388ebdf0b79f04a31a2cd0a368016f6651cc09f3c549869caef3205e8b) (l 0xb2982c964809e1a100dd6db4b4011cf50541de5c670b79df2a8eb9308c154ad42508564a97f57716debb92a38f7d2f08b716599c5efab7c2813ef02098817675da14004c4bb37d2a40b041430c1e1f58815c85261c34024050ca98e54bd77a5b5ca92f08ae5610a6938b5f5737594545c5d29409f5d157953126fe06da794b61 0xa8585e8352bf56dd6149e91222b2a982818968970f39f504a8a064c8b963997ca81fe0a25a2c88605f0ac629309cd4d8fb739e4479acdab38a9ac2e398e560d4086238732dc65c954c52ed7245b478d018a400534b47716df25c3cd5087b71923783b06396583c480a62387317155cd54e530142440c0b64660700f42ed04f62 0x5128122a050c889e694a961c42c014a35a1a91f41602b1ca5fcaee21391a4d486f373514db4214e215795e0d4b3698ad2d8ca04b2c480ae55d58559913c2a13294de44462c1d7bd15f38256fb5067d53780d5ae365027d8a05097975633279ec03bced5dd47d29faba7ae7ab25ac8ab262e8ea7f2c90a4dfdf4b9f2866334205 0x390e50d21bc6d0851b81f4e0d50240572d69855f10f0abcca13298d3cd601b0992bfc5585b22e7862014be56d05028129faa442e55eea09faa292f537845674aac6adde7f8ab0b645cf5f2a3112204aa280b66194bc497a9a40286f1b42d490a5eea367bb8b73508eefc52e10a4f04a88777da833e31abf97755e21783075cfb 0x1130650142fc5e0d62858a5405bb7995c7a8281942015e56fc5c9d7a069097a9708b01f6a502fe578829af2b7e289409122ca322d2946a44e12f59015a41b8a1abaa6e6c1305728053521bc5a9214b38be28c403534c8895fe3ca8b64e626f5082e4a730ca6f00a5e8b7dadf8aad2d8ea70a9c4b64abe659812cb12769522258 0x32845d20113f26b8020475fca07f814df1e70f25dad5c5f2e12b46414e81daa638c2542441a91541496f16540636b4b9e2817c550ba631488aca900012083cc92551c01229080c1c4f1913222d9218951a0aa441a903c804020159e7003363cf255cc07b717efe5b8b44bbcf88518d582bbaa813e690de013cda16a485381579 0x283435a2f53d09040f43489106a5eb0bc69700805667ea03da3afa93415717cde177ccc2f001f0cb1e745db2e8a342838dd62fbbc89940508b162d5dc144543c05512ef3e315cacb338b7a6f845c01409ffcbe2946433d094e7040f51e806b0d4b0051c01229080c1730852a8ac12e30bf9682476a9e0bbf00c60338baef5050 0x55757204faae017ad80ad2c4914bce033a9864c150870ce00d0ebe2970f65717ccc0b83a8ad133bd555e444c194328b3c2bc0a2c5dbd770568e5b578b7dd6d4426b176f722cee82cbc260be2b02a7f2e82b24a937e35a3d95088d2244f5878a8a4b7939a64ab62d794bce0278f655d152e3d2b294120c2083cc9295547cf3432) (l 0x8da16a443842f1ea3608e3acadd557944250013b22f93b05795ed52580aa84b8f26aa9bc2abf9609701c74a1ab934e054b46febc12ed58866232c98d8a06f6b4a28a19113cb415326501b0eb2210470be4c6adb4aadadacaef24f5849444695d5d464073154c8b12e4959b54c8e2082b6883d40b5e3566e45f28395325e216d3 0x280bcd46001055a68b5229e41465aaf2e57a91fc95465484c00c7905d4a4c53e368f300010a5058ef253541fcb4700bc1ab8bf999cc5ffadaf2aa424110356ff04e804081e68bde5f0afa8b0561300825bece42010216c2855f96a84886442509e50292c51818960c18d10207d0307430dc053b3d5c416500084ac669f2a7ca6 0x13cdaa88c948983f91aab952169eb3335a152da95a572135501d8d5c56957d85c4de9a62dd4aca2de2ab4a97e84364c715d7d79954109192cb92a65456946c3ac88e17cae055856dc5000cda91c9b917cc5f26515f0509912c00c8624b4704bc2aaa6e030c2835f2abcb298a64b3722f96f4b816dc55994a6175db564c56c883 0xf208e02cbc96eb5629565535d65950b8000bee0182614a5655594598810a46bbad58a557965958402c154654b2c4fe280dc0cc5a8da80e6158dc0065471d28a752a2ab2aa030214fdaab69045a2677b4ea0332b4c8ab3aafbac1c06b8204b01450754c31b150c9325acbb3a827e882934c3d75652d1c32f12a83bec2aa9bcbca 0xbc904145786f5a9fd2e6f4a5bd170dba0fc04092c0b02df9054ac28c418b85801500d4083503ed4fa1201f9eb336598146e5950085c8cb917fc30aac8142cb52b2b950164b6a5b9135e9d2ec680ab83939f57d5a852fdb827b0b89bd34f5bb55975bd156c52fd086c98e8bb12e67ce2ac9098809cc1583610d5359196aaab4ea 0x11c0855eeb782b1eab32ad4ab1a9b8a410275442cb10083aa102f816012042ec5805542c44562186e029e8a94aa6281014e52334acca842a0052d5208be40333bdac57b1010a1d0a62c19651d0fe2c1c5b9496044a6197286c54324c96da827e8aa934c5176ac432d1c5af1cbae2c663c2ecca83beb6bd02aa6f31a8c90a0a8 0x80e3c94001dc9c2dc6c272e2e9f14b6b112982c6075c4c19fa70a271404d0ae1e2c3cf828eb05771611a81bdb8aefab31ae2038d72a051fc92d22b940c0648cb3e8147a5b9568154a891aa80ab82821960f31616d0b02a8a88aafca412bade0ac7aaccbbc285c0007337820e9a820c9a257aec5306b026dac566959955f93129 0x662b3046027b57805c572aa029da89c66037a1d0c5ab24aa52e62842780cc109c3013daa131bd282ab8ae554040851eb4a2d12826cc286a51ae0a08654a7d4d3d6144364c7d52eb03fd077bd959c511bf56845dad48404c2ea25184c60f2e8b49ad3cbaba886c98f8bb52ab48fb57213f5cbd6269c289ccb10026843a2754a3a) (l 0x64322ef9a1a81feaa11ac4c00c261822aeaacea81ec7925504a14f552145a0fc398d3a80b52ad32835aa819112853d5485c10be29287ed6e75109943325e10295429ed0cef5ed53e050b59851fcc2995a46599f8bd329c88a3aa000423f4b992b8f894348b732dc8b940963dc99f5018023a00348cfb56954264d1af84959442 0x21335461b514972500094007c9ad81fd062b4ca3a273503fe37560d40604f42a8802a414aa555b85113b0fba88b639213e4de75218dd4063dc9b85421374f090a7910aa1036f5aba454640325905ae68971576a98090151bd348b052b74f0801af2b99a30b97a55e94eadb351d0731ea4d56502e020633202b168d71a956a94b 0x69d70e5e9d55e578d40677c045b0851bd1401b54a4a298daa1a5695583c3573a5ea157f557949af31184c2a83b947e0b4496c946d40d69bda8661f698ae1607fe20a26060610a15a281ee1a351b54a4a29abca02aa07e3d280ff36be4d187cd96f4aaeac29ed228dab0c5043ba75c4c23250c9ad14a14a013b022dc26f3a820c 0x8262915625445ce4aa18851f8da2898c115432ebba940ff853d605e994256ac655f5585484942a855540fe7396086215a656a55895595125007f310b882dc9cc0ab4caf7ab9181061080338420ab992f081b2f26853da19de23d9305abb8bfcb4f9e62b338b037b7c5dab10c28f61000952d0bc92856d5545c35510026fd28e4 0xb7dab059f0a1abca6173d32105f74d6b432b14a820311d72eba6984af68ad7a6296995211caace8ac52c480c475df05c8286ae48aefea8d6a9b8529855e533bf1053d56775a5d6c25199f1667053303142529580137ac6ab6718859d5416a60a80132005455c50b9c33de310aa328d86616d4254398b9a0478058856255b4501 0xa7acc8c255a659212726f5014a967541c29b0e19aba9437941f04657c8af20b7dab0abcaa1b1aa5190870b64f7f50d5c161cc58d6615661321c056bd17c930db2ca0d853d56572ebc255a65e18c02870b1d73aab6ba2d70c920c52982a495322e56525565793802c9efea0b0e7f98542509450df8ab941f0491995f6ebc8af20 0x959ba55d4c040346a5c554ab552d12a9f5317b385972b3030204b8c56429024d46282960b579971e518566eb2f4abadc85694c26307a0328ed25c6b550b1cbaf0c56c9408189ca3adcbca47a14a08658a25756b552980c919661ab800db944341df135a6959324d7815d14cc0e5095797c80c0955556156e48528219512b5158 0xaf721a104caff50799402652582ffc1000f8b533bfaf532b48cb344d591578d655051813eeb95e36454d8147c23f1e95c9980b3758f1715552d128300d831bb3943a1a85c315b25f405c2305b1e409b70ca3918cdfaa3ab569d2e50c060763ca3b53aab73f0579635a582194123ee56fe59cd7725e594357a7d5c56050c18f33))
(n (l 0x78b72dcfc63b63aa9ddd25e40b01b5874918485e39c8025968041b3578c1a56d95e2104b9dae6e4e6dae0bc169685e3c7546414604f8025c756e66ac80401e36ef01ad5ac4a04793008c7e0264805a1ccd6d633cd948625c9583d56a500dc667741e49665a3d3486dd4040f6f91f82d0e6048883c5ad4084d8af1ce0adbab78 0x7ba2ae02bdca265c1978401014fc40ac1e062a4b36356fd45ff8490432a00607fa2aaa12ab533bd44003644fd63341dd25c6040954cc1d5c313f2d7cd8b4e96805ca1e1aeccaef16340d7852c1ca391b9544033d88deb92d58b747150f2b18075007e02e889382d4722202818f2adeb54a84889e65890e090f80252e86073c53 0xbf01744499409a545311c917e02e889318064318fded630093f812f2814b9ca7a93db6a838c8a0758baaaea9baeb65085fec40a7378a501ba526024de2cade2b384d4597020299481583c28136efc8ad56a62b561b79cae8abb2958a782c06a880360100787f2995a9560e51c83826e814ae4d041e18083150a57889ee549604 0xa40b8a2241ce970ad5b6eb392c30a81a47c415056d55c759400ab50ab3e2be09a82a0a6277bc53d78835e8c15ef279578d9b51b5df046b7f92ae8ab5e9c05761c431a56dd435f821d0ae8aab7a9c7cca81fe512f20b55a8529537a357034ed681533bf2154196895aa170c5e897e02e8a3056f15b36d172455d541e627ddaf80 0x195a82bce2ab9809932a6015220d88064f5099882c5173c4012991c0a334aa89764b7a3f00828b01588600667ca29e0caf5209544d5f2d6e96ced034a69c44b8d2a637943685edd78635e8d80084b3ca51b92a731435d170c4feb5f362e8b5c319b53053c4a72592161e52997bcca0f8266d4c14dbae74ba15475d2b59e55d86 0x9dad40ff269dfafa4a10a813e27a26b51540ac4c520aae56ab13193abd480ef71946000ea9f2b3c9d4085f1a4b99481408fb802600757294a5ac04c4356a47e0262d36b534e840ff31e654c46f0d537b00496be2afcaceab84a01ae64990c32015032158e2178550cd475a4942b50a0ff48800bb325b3d5c3066008c0b309004 0xa657011e1b7acee7d323c8550b41317843305a02bd9f220b5e10cc32985a0c07695e204a4586de22b3be8ca131de5b72f0c6957283481394cac35708ed254ed6abca81fef8a72117bcdc17747b284cc9d4c96cfd02dc7d12c6209b8193c721de491132027e221310d51684299016e77967e8c9e730133215cf90ac185f46519a 0xc8d5247d09002eb83b72a18c41456016d35a32d85745f2985460aa3ab40a05745eaa9bbaca2c19f50282c2e00c5a80c5ab0707c51ccb9a9003e6d78a5e254278855256945f05423548d0c4efadd3c5f29515df5296d7972efa03f4d4225c9d6ae5098de280905f90a7fa0ad680b665036df251f21600b981a0612af546004e5e) (l 0x12cb478aa14aa6744288b08aa7ad34b8aac1865f5d4c293d26f4a9d12226468b16d42854cd835029d02972b56563d5794050cbee00c72ac68660758c160e270a3e1962e0378132a6613a551206b2c4f5205941a1e6a102f81602728dd405b8218d25453c45430516178b50cf8a5269e1a968f054255a115805609789552d6965 0xc5e885e1a87bba9642c080b8141103ffd75196154c55153924b62158a5492d04d3c95f2d7de50b57a55e4d7915a31565330c5792554d69e5995f00ea160dc2eb6e0557a5a0af914e28d2198c653478a21d87b7e1f24a2b06a5757031e9ca809dca6f5068a826154be5bfae2aa02512f0e0396d40a202e5902423b9f17705dc54 0xf1253cb9a9003ea1796556ba3d5c79555596a1500179757b93d0be6add9d7635d7d5826a505fb864baad8a838bde143794026459eeaaa02a70abca0b102ed0815140d33f41202c83ac17884e4690b0164028c4aac2a3f5cd14c36255324cc25ee3a530d0ac05d87e0349bd1f49f904b12b8ca998cad290fa4289370390912030 0x83c9314b47a690667008a07b046a3f05a00aa9baaa6e32a2113378ad748aa0bea1995a6cbbcaef4a19c0f2eaac2d46a012b1ebd4ab1aa1261a05587e5ddc0f7834bb9aeded05202e053235e0d6f14872ac00c345ea0edbe690e5a126d142d4aa281470150c5e9281feb8a20b0175d50a47abee284a1a9d6531baed64c547c227 0xe84a034420683f0900486df0c0b02b4a2f1ac647a209f090788eeab58c8c5e3cea29a0579ce577f485894e13a8341f84805a012afa25abf895537978ca00a26f6a1846b2052987dc02f38bcd286743cdab85b22a032888c94ab8b53a85852d090040f6a9462b24055ed1bcca1c02e48a0506200ddedc31b657855a4314aab2ee 0xa34459457dc5015566560ed65095754056afe553102579e5b9e757b15116515043d55957d6aa5f940d68681a004b3eade1c02f94078c605e0d2f194510a29e86a00ab28a4d7daaa020874a2b2f15a307b40055eb151a7e796a950cc482c2a92f455d0d46210bea94ac2c07ea4808592543d4cc3605db0c2edd2fb0b48af401fa 0x597815a94948b74407721c505681b4243375650b0a50b6eb03bd3e4fea0d20a2b8978ca252512002336778b68287140dad697434241942069614dd607db9080efc4d017f597d950c5c072753965800a5aeac188abca13d92f40bcf2e0f3eab02d56ab57f329c814a32caaa4b0800a1f2a20a9254c31c6b2b18ab984c0612440c 0x570981d753114bc65129a814440d9d94ba3a86789d9cbf1af40a263a7b659f8e4bd2dc05651407de5092941fa15259755971d1e855625ab57a250095331016525978d9bbebb92b2eaafade3da0a068ae28058294820689f1034fb2d0d0e28ea6e5eb8bad280dfa129a8c81885eb1a2a81de622978ca25359a00874bc040301db) (l 0x45f79466bc562d77a0e83e0f3ad62a18bd66a362bcd8196063b46410ad152e60e2631b50e49217c203801ba9440c0935e01f2fa4bf4a99ac052935652cb0b9a26cdbae5358c55942228b2428b2957140c35e5c81a068f9abc993e50aa2a3bdf63100a686ba3a81dfa12311740a81bb30b49228922082d5a609f3444f9ac71a12 0x73088d8a045358471e42780b952a8c5434a3506b167501a80845f62bd9299bca038c6447e111c1b1320bb1dc4bd1845f7c54dac29500ac8aa6180fc42294185b6c1cd7141d15b87dd6f0dd8ffa91c5f89e0734172a4cb9543a7fd4b54991fe525828ac9cb2928181b931cafe2de7c847ef41d1c12e23d0af62fa8bb2aa664d04 0x120e6083831a8b0a49ae5a06f49f6cb79a36e632491317c9551bd59124032620e6af4e0b903846b1995289851b7330d281b84284bb69090332a5130f90ac1681fee68d3c101314035942d0e8b8e1a74e2f2aa9d2c5fe5a3e75fa951d74fefe05fdd77ace3f315365717f2a14ee0befa934fa55c7fc512d53313d56a51d5386a6 0x40ea1253dbf48c6551f60a8ebd15888cde729a4898be4aacfc0bfba9c7e62968f9d7ea5e5553458bfccee5ad5e859595e25a92965499c98c101316b05136c43ee560852e551c067a9339161172b30410b0728e6a47e55ebde525f5dd82daf6481d5f95eca0714b4a50a25847132027e89a0612d174581b73f4ead38aaf383059 0xfcaa4d3ef51099aa5f118a9054daa0908a29812a2464b02507c427c84ebbcb74c5079c408b7af98ba424f8da1de7f6bba288c818d82a441b102c6d51740f92a0054640c118073c656d1e615803cb485de103aafc238f52b88ab5a9536a2f5a810c67b2d2afda6394d438dfa3ab986b207523802b32a550d2a5b53506b05b559d 0xba6f84234f5b356ac55c545620a9b5412007505989541b063d945350e9b8de73105f09ef14c41cc998116aebe4480012342d5c52f28ac398b8ab94a9108e26404fef6ebd9827f1d108c070b7a310020fc1cc065ad80ec8c8f117a54c495643353affabcd287c0389b290a8cf582d0e65269daabcee2ff36bf32f84a71fa4bbb2 0xe8e2a579e83d7d72a50801c0880cc4869439ad251a1d33aa85a87df28a4eaebcc03419055312059232109302f7656067f2bce57a09118a9f9cbe929ce9093e368f30ef001d0a3dc5f30c67ea5de97e95269f9a80da2aa834c2138c2f8a6020a84c4f0004242a8a5d0383e889aa6cbf1a8b45c54500084e565869eb2716f5b98f 0x1f45d694246949fc2cebe751ce4afd15505c1ae8cb791ad285c877598a7f5084b5883a069a627181a538defe2b6068b52031057a59d045f7caaebebea0211634a4086870741cd755d6975d550b50c527be18c74212905efc57aa5d04a040e8baaaa7b8afa4a9f1b4206ef001db254507d6147442328a52eb4a53120580735852) (l 0xb4398a30765033c152a8f5a088013ce0a01904814600828347a8a228a604bc8d067f82eacbcbc957cb1205c8e2a579c7852a14628c0c575c735dd7d454f8da10a3bcfb1403ddf17eb5269faaf40bd0a8c49b74e9c24a991fe40d7465bc8d695f5574e9857c76628425ac069a627181a53f88d16a4024d9882bd38dea1d836d31 0xcefa9a6c0e721c91bf0719e642aa6937f4abea075cd3ee494f2b04b6b2e29a6c872d2d3e6a9a4f02d2281be7990a2c2aa02051ec5f98ffaa65720f0961a1a5cb4281ff4b28f291356baed7c3557d55d5a70b4aa88d2d0f499a01fabea3498405fe561a42ea3ca9b14ba1297c751c1e301807c0b16b278cab232004352beb0900 0x401090bd538bdb5291e5400bc728f2a095e3942d5b980bd5fd01f1434be9a0242cbc347a1971ff501afb41d167005dc580553681ce40972413eeb0530b7cf093f002353841b9b1414a04e8f0bda406a3a0469651ed2b2ab52ad2a04fac0af8d90c5114e196578be12a26c1aca6c2280621da2b672f86be22faaac99ccbea29a8 0xab9738c55c147940f3492a3d2869971ff40f0461c53924fe84048a80c810beb81d7ca90e1f35579c00312bf0283ad09010de41e32d74b24a8f4a1a65c7fd0883c8714e493fa1012077864840877ea29890a0eb800f8141d68480868f28d2e5c56bc5e2d72a72087104af8cb5d28a5fe12e6701a82b4353c4a756762fb4a1afa0 0x128a79546d90007bca0fb72407fb82d405148adbf6d42d4f52896b22ad474ea5c9128bef87d4f9d83fca001f6a2912807bb92434a750bce16a12d61a03dc3ea019e1295764d3b358d07c178e69a9565717c13de3d61451e503cc0cfbd41006ab364000c62fc6a324306285ea1c538b2a20df6ced030286d8a8e8d31418a086f5 0x98388272ca6a1b79add4a19b56d88d660ab617f1535b92a52830b6d802710a2e12501829ab8cb621380b553a9b62e492a52830b839e78590b84140bd05b78e58481afd3c9b61383598061c413965350dbd8f5d352b2b8815b55e069f92a34204b50770b9c72dd59b8d192c6cc0c511ccd0d4f429d58e800fe055001031abd7e3 0xaaf2cdc68d0d41afca652f729d58e825801dc6a8e7ac2a32a64fef53e17e656cc12541ccd6973f5370b1329fa9f5b00010736eb7eb293edeab86a519ecbf22c9093969ada8ac72b267aafc6aa00206d395f9d880241b0c5f2185930d5ab62adb0d7ecced5513003212528b3888aa6694d76d88517092b34a8aa130b928481af8 0xdb50712949b451415169a408885d3ea32f8ad3c8c1443502f74b6f280064d6faff9554fc27d9f5426421ddfcc10f6dcbf78c853ea9c41516595d88e327c944d4da2edc08589879f9642eca42ca08e86ce5f1925931b21b052bedb656d8f166bf41aa0029954ea6c15f2533d7621458a8b0c2d47eda986a9b8d0819d8480e6f82) (l 0x1e1929b95711f6206cedb1a2530b498ae24a9da33a5705c244e2a88da6a315fed7f722ce9bf800b302e2b7eae2aae087ac7442ea11f2ca519a7e9a9b3c2186bf2a27091b2c6c701dd697d1a8007169e9b65a8160afbb5cb17d6f72c2ea7563a026a3006da3715f105c2bfdab04beba98e2094d4e2182884a2c5958615f15a8f 0x6ff922c9fd58037e4affe0715d0fa901a48bc1557afb4378a3a29c47c2185b89423e5d405d03b4e3fc548632aa01dc0beb2840ca00d966d944e5b2ac9aea2a18528b36380ee70928004d9b656dd44e1b7d6cacd0a14f01bcf8415e581d0e2a8bca086d40b142f76a599b6d7d659a3ed1b5c7c01e00f68ce962852cd1f6b5047c 0x8040c00c36ca5101a45d2fe952f1d171c5e0e2fc5aa712855258cb2815e69b36bf9aa0eeb0a847a9f38a51829a71feeb7529d58e800c0079dd5697b4d4a4b304b62f508b42cd02b40bd31e754654d1ea4a704345f91b9cc9ab16b80f044d022c059f7bc03991564d512456a3f2d5871009d04b410d2ce2d57b168354593fa8dc 0x8800bd4386050ce05d740dd6fc52bc51bc4208b7cd900bdb28b4a01b69308baa7d7705eb8b55b956d9320843a8e256aa5ab16145b954c549f33549d78162105640834a78130840719928157b4e100e0115015450f01f8c361d13669adf84717c0c4002b5685d88bf92fc55d0da86eb49830b1096a1b666a9e2c8430529d46f01 0x3d85c41d03d2c46b0fa8e2bcf296804f416d1dd4075450d023681d07064d783d4d61c8b55120081c7fd422e87103209e288538440ab8a515967cca29bbcd98ac98242ff8ea9ee548b991f9a90c44ee7500d0258808be280e21a03dc3ea853c745c71615717e2d50c1606c1207f53801fee0b50062a507cd5665940e426b32ffa 0x406b8e161b51f1427d2388d6fb2dd4a6b23852394a27b4b924a861634a6d9322954fc2c1186c581f1bcc0e235145225016a3a5e5b5a29642e225018231728d08ad5000d0ac67fc2c0707107788547412c00c7b564d045fc95b30794007091901ccc8486340a01dd6bf0a8f0a392847d1aae5695b4e22942a37afe8b1a2b9abbd 0xee6302a5308b071c5084745c71685717f02c04e971cd9d5fe947441cd584b07d580c89f6cc115ccf4554a2a046b18351c2bc8988db08e43ab0dabf0a3a107f5a5c19d07349a037bd12823bfda8060038fca0ea9c614effca0968498f48a6a167462a0556385879362726aa88400c889642e8a55c968c91541718346b0dade44c 0xf6600839cb21658df4cbce2e66123a07ad70485289d460456b6a0a38587936272158c97d84bc6b25251c2a64c139825092b36b50a097ae668ea38577d04ac1c3e366d5e95d59049c5a30d8b8ac13f8801230fc8d2c4ae8c5d590720317de8ac145f7966410c44fe35a314961aca511c2e8a816509061634a6d94aa04d63a529e) (l 0xa83ac17e8beee7a80ec6e92c268525c1024d152f52a51feaa5a2e4abff50d7c000cabe6510d9341dd22d7556cc255ccc02d42d7f95bad7ea52103b4c5ecb9670b066c596cc025dda060462b500ae4698bcaad54bf2a886c9a14bfc2841c122c1081e394adeaec4ed146a155421dc17b056129abaf4caa636b807b4694b79286d 0x4357fb5ed1a72838a4a46fb138842eb25d4549e83053caed5699659576987a36fb076bb563b4fb0302a6e1def7ebe72e58106efac23d1d1102bfaaec2de4aebac109cc5078dfabaca8521d196023d8ed4b336d9d75e5941e410845fe46f70c2a251c64eba8c0a084883d98021ed2098ed706e12fecc3b0808280ee02f2ca2230 0x20d4b37a807371a3258d9e67013515eba6f563d4360303f77963c15106e0353ab8b1545b1d0ed2c06b960eac45f9bc218dfe1853a2a51d8c6a7166f7410865d95f69730b1ea963614eba6a04007165078001d850b3c20e75150a4b8204987418611fd0a21b2783f165fd5af42a01632a41ddcb5e2132027d45316cc275ccc04d 0xf630541dd0d504a9d58e825801dfca52d9a26a16a803abd2e66c27e20814a00506c3570a217ef04f5ae5417e8d97d35ba14d76beb8294c15132856a046a22bffa821b7c2b54b782823a7037d81285a25e1ba09c05a84d4e3201a59642e9d5093df5eb1434d258d9c5ca14ec12bb10266c23bec0942d12f0dd04e29e4642a4d4e 0x95346e261847d9aea7d928e075d6cc2f5818383b2057655de5fd150a4b821d1583b4466a056fe6a106853a0cdb8aa7e26a002e22bc719aea8a51784b3800813b41bd7621f89c15941e99c401bc2e356aaea760e32b6ce20f1612d62de4b7d2827b762dd0b1c284c84485e2401651719abc67100803c6ddc6845e2c66001b0501 0xb2bcfadf8b532b0038d8ec599a11ee3c1c5ce000c3b000be20f1704a1c1f61781688181748e2638783041371c2cc0aba1ab29b529140c68d36b6d2ea48f0802711d121c5f088150e681816771e2936cf5239e8961c490d42cf80d2458e674bb58b19813a83b910ba5403010bf4b30a34e391542ada357fd5037421d095dd7331 0xbd9a875a1afc30e0db2578900580da18afe4b06a9d58e8439536b052a69190a715388392857b4b2a9504ed522700c32768c97ee23f14e832901866bb718533eaad62bb08f199a6cdc004ed51a6895f556f871738038d9854e128f009b3b0717ea25ab096600a057b08951f5eb90d709e527d47b6d9c41885a8751162c54b2b2c 0xf50d50829d5ffcbdb2eb083dd0dbe9e50d7c4544007adc2fcc01bfec0f86d15b750d17025c1555aef05bfd474137ef1237889805cdc00c33fe1485a3001cc3ccc655336224753918574d5afd8c2d87c04fd8575958a888efb5029aca05f8e3eaf9762594a1322cefac266439398a0a53aad34b62061a020535848502d50f2d36) (l 0x299687e4d4a8f8fb1102b58a891295805470619cbc018412b8a7f4bf60a7b1f0c0a09475da951f065ac350fcb0c60534f344894a849c9d85f406aa8fb8bec3a007e485389ab02dd4280e29ed64a50bf7b650f76a05b7d425d09b525b550b5009b4d27d904c90a7bcb382173dad84b1fad9aa132beb8e154433d013428659190b 0xb4b8ae829682d23083153821a126a23e61c4cc0a0603e2888137200b8a028fb8147180413d12362b01a5a5e485a9929038807681cb49285fbf7284ba16e80de2e10a08ba05e92c92943dd11f448d7e540fd00c26d48b296c0f503567605ea1c61bdc829c413f61ac94ac00a70f7d81f072b352ad3a99687e4891295a95029bfb 0x36cc36502f733a904b0c749350990b8e56a1514c1e01092170e2240537f650182d418aa745ada3083153ba8f4a7043424d447cce2808ad26092818831028528ffa0a392ae3c200951f4483973d2c3480965c08949f140574115e28092d88363c0c29681be418a51ff4147255c784012a3f04a1cc5176c540ed0397ee580d524a 0xc6e5496007822ff2bfd2d44a14f4a06a1bb3784a0a4717e41cb19a8085c760db2805bb4bc4264424ee1423e9415ec529004305919400372b18ac24ee141ae0383874b918b7da839adaaa1423d428f8e547412c9b801e0ea0428043724053c4b282bd2bbd3825c41d1fba92cb1fac76a46a886c9a38a8e38ca9a302b5697f9d58 0x2caaaf5aef4e083a24459017bf5343cca560db30b14654d1f70b01dd4a71833a166ad2e216f7aa22688ba43a24d036d26140073100bc0533269533239072ef0511018b7128291cdd850a399951f771423e93d5ec529057472f4c2aa255e536eb4d625605b48ca2c20f5029c00584fdae1cc282da58f832d81c5fc2c1c51089b2 0xda937f9500407c0569941d595559458780b2cd89c94e26cd51940ded358b0880f3a5ccd2c4adfe5e005ca1a154eb072535378cb099500fff58e17ca014c22017c426452a8e6e94d5e1547022527c5024601b43551608eb8c9cdd29a8b0a8e3f2bd940e2b60bc2050061b771cdb858d560e0959d2ff9d4ea4b26e02da0606e4f3 0xd47400786aa39f292845b80ab646ed5a40c0b812e12a116d34f85445d8fd435f92b4094980da3a017dbf141561816ce48cb4d3095f157e80101f13c7ed00037ea83bc6783ac84b1fad263a017d575c03c3564e473f3c0be802a60c1822b7aa09a9cecf7ae12b3e200ef4c4246828b81284bad1a38ee2fca2b292c5ee912821a0 0x51331911350362f457b10b2f96a4207b577ae14be3ac90a23ec3cbe22eb01ed00bd89414cc5b321e494b772fc6b212a80019c163ea000e0afb4a6809720a8d9e0eaa66922825b87a928f113da94944e3c0b81aa806f55fdb39d8f83deb3e200ef4c4246828b85a84ba64ad34c21422d04578e00c1f537ebed29a05c579e4258f) (l 0xf607bc1e7d03310f8800384bb33da53404b1b3d985879782cb2b0f28657521b5c556705020352c65fa02993490d47c4001c25f694d3e45123435f019094744dc00f1051b0183cd5c3b8d43c6a15709c525e2ff3a18cc5782c2eaf92891ba624055c495d6805232801a21b27432143e1d51ed792a09692a827a8e383cbf32b479 0xd550066f7d4d7101c7e1404af635b409f9a639dc5a0ee71843a143c5fe096266de7f42cb2a12392ce55a5efd500c449a095a1f689ba1ae8c98e54fa94e4383be93c056cf60d6171d2dabc87b11eaeb4a1751237e650303727a565a57c16865c1074634b24ac8aa026deab87f3d87610bab7cb818f6b045c317c8509747b4d830 0xf08a1eb409e002c18018c9149e5c1f17b433066a06006324527470b552eadb03a5a8743e20616c08042c2401648547d3c033df81ec027e7471680a1dc05071681605498f08d643c9755ec52729a785f9038c0bc88753fc8501797c163ea7157485ed29a1acc914baaf61e410886d6405c3d7e4620c6b16659220306a2522cea5 0xebafe541a89763e109c891cb11a4f9abac66b711f885dc869e2ca046c48621675866b1f4f5286480609ce8c6a427cb1f0501e1d7721a78aa80fbe41f757c546f4033d301621350b123940d47ad5e75c03f04008e9697554432cb414563c2d1d550a5d5015957cca67737cabf281d1d3d002091a3c5219f42c5ff321138794f28 0x527c616aaf8c52f9651ec51397630f5625392b9d66d31f506af00f6289c0c972c3a98637c94c400cec04d6e546ae255537092eb33d03ea4d5a8be11451de2d5c44364d2e5073431da01310a0d51233ac3358faf00f6280c13976396746350cf4f928f5f08aa1c96ae221b26972839b88708be28790f907e5679437a3391f0018 0x4b918007317c041a84e3841bd622cfaa988193e1e9bde89279d809f279ba0980de44364f1a5e31549baab11d2173a5e39553766162428d4c541fd0d37635d0d4e4be5947b94324352131ebcb1cb0f800c60c454c0f5d52a4f5263df350ff4fb459a83d3f6afb28de8660e5963d33e0030847aea9527ab88fb0af14bb90d302b4 0x4364d537c55467475e4176750e3414da9594d5423dc53a815c3d628ced02550c18daca8b963700329d94f2acf291b418213fc9cb0eb67616bab722bcbc84f49ff57e55187c4fb136c7571c5077713504b436de39676027329219a83d1d5c7daf213d27f95f85c4baaa5893075f88f065f392a80bb0f7aea2b2c00e20139012e2 0x79f855167544a5987a960f4167010059402af1d52a08450bc00afe2c04a8c383fa2938f59c61668b7b557c928c2e02183f263c7e54242c6fd0572105ca033415f20c91b41806a427f91f95dc0eca06562adfa1e750cd15c46d0d4e5109fe41bd08fa6a2293adc8e30b347ac617a3517599ea545e2d79250d7d9f5cf974c50434))
(n (l 0x129e5854cf9a83ea260d4033ce7e94e8e5292ca8a16b15cef1ca2ca18cc21e8d4aad0f5965fe835e4183175c8e564e8284e3cf4c307e47bd0482c9f95461e76026163420bf41a090645711b4183942981a909fe47e55d95b826d40cac5ba105fa1b35f4cae2368307281a909fe4e598b30c2b15e459cebef203020b38460152b 0xa030cf476746aa15f05cc4354ad0d6345711c5fd0d7c6a72c1ebe614b2f07b603c9d11553768976726500db359ad66a53a144ed588652c9a76a14e80d946dd43445f06c3eeafa2e2fdb7019b2f8a32d91261f557d962844c67d653f4c8463ab8d2ba8a9ba84ba19a62144860f942983417e80a9b176527cae4480b7a781d8d4 0x4ca090614b2b282f20a1af88abea5b596158a475a06162abafa4712976d726e5794616af23603441925184d1d71a83d65979c4a15dca790ae44bb62877a17000135e31c1777242711431c535987d4067d58b135018322638d58481afaf0d3571c34ea30a6e5954354b6bb62e2aaec280c21aa5686b1a2b88f557c82e30c257bb 0xf055f8cf00ff08278e7420c953841350fd1b022b8de2f286d9452746d736b09ca755a8bbc6a7e41eb2cbe33c8d4e308b603e1d1d435d4f942cd00ce84a9b88e52a82b4b8afa742d5566e50dbfc6879855a82f602018e807c93115fa0c4a2788e2c65b5f475a9e0c522f80c2fc55b95c5570b50ceec00a388ed6d7d1d6b0b5921 0x1afbdea05aabaa28664c698e870c1be15c61721576d62a05fc5a2129ba02eec815787243b78272e62ab9922a05fc5a2129ba02eee49902e2ea3e25e0139915e700b7c1419b02d4fc4f7ac50cc8afa23ec080576d41b776916736ad1d74895a5510d93033de397150d52f2cb6bb7ae30aedad5594bca60cf4c195cfd1ca033415 0x7382b397965b5f7909ab58f8b385bd8649bc55118a2835a89ae076d65300f295069726506f41cd0c94a6a362ae59915f52dab78bef2ab4a1ac555d83aeb6731d51f1653c9543ed0b80036f5c615db53bbbde637ca1ac555d81dcd3702f62b9b02c6d82f60abc33ddbd55e7c0d5f592a80d9c6a08ebf30020252a15e4d71ae848 0x2b68a7da4056c6b624260061f0093c1a645a9172a507344364d4150bb437dc082b686bef62c0ea09e55c1e86a4ec11018e578350056e51d42e6adca0050c5b61487233d05aaa15ac15723411dfc87233d061d50a8146918e3312a2a664033dd95128bc02fe278c4a3bd828d8a9a7a3b1b1e5ab91ddcd22a159715e354df9229b 0x5b754056c6bd30187c084617e7d43261c7518718be696675c082cee3ac2be8b5a1afd28a79622331e2f0cbd0af5ea1b78f5845bb90d3cb541fd2cbc045d129fa1776510d93511431d0eb6aa4a031ce80544e648aeda82b94d41ca90511b54350c3439df4e0e53e1e4129582172b550942fd1a74680d1a59a0c7a7e547514ab5b) (l 0xc04ae122c00c1381925318ff6c77739642613556a4d8d5a19b065d8fb716bc7a9e5c7c27098f7458019b1ddce587931e3dc5ad0aaaf4c5a01bf624ad2b116e4410b42a2cd55e98b5172ec8b8f5149e115b1a0b6fd30187c31e68a558b51638f582168d508a66b0b15c470b18b3540ae3bdb123c5a0852a14fb48ea3c3ab959e1 0x433e0a10108296135cb5025c0b2c094f013943812025bb0e23a31a802f305cd1775885b2a8919d679f1a091e40304e1988f36e3d62c528a797d18d40ab84e620a0faa454b178094d46c67571e2f0cbd7a86df881ad500e61598d79380944e064b9642781025c42547b960b584560f43500cf295548b9a2eeecabc03108d05c7a 0x6751611d403785f67834d8a96a849a21e47082864c1afc1eb0b2e55c1e82ce1a93b033dca540cf41c0920af16a2f6f68ac98afb55a0dbc7acb2f2138fed554ddb050a3427d13377b526fc40d525436de9143fde994095f9511b1b32e4d62c530b8a28d89b17e0a087ddc8cd7c4480a25ebc6a00026d3ab96e40b2d9109414f40 0xe46a0ff20bca2d643a98285092195b90c2ae46dea2280aaf954fbd9d55e98b5161f301bf335cc9610512be0f5859424d10c33dca55187a654f2dd85661fe5020386ada8f4e3d1b385092b3030a28ec60597adf96e45d8b9076ba84a6aebd3c81831e0855e2f32005d988c5408666bad7092278a0fdc7ca281022f86e480aaf97 0x1e0d78ae728c7816d86ac40a9f566c5e41435f331728b160306c7773f272c7617307f96fd508ae5144767557a62d4587cc06f71d40841abcfae42daea3d595e5b9034e0d18f1e3cba114128fae6082fe708f4e5b51e8d0921856fcb7236f5bb16c95bad75d475b04084a063c2b684c249755cc0f167feefd508a71d71302106a 0x54b95ae472b2791722e9e018287023881a995a86076d41c8b1779830e95cfd19d679f1a08356c788f20c0662da1728b1629953cbe8c6a1d0c18315507d52ca58b9d5c82bc5af68ac986df332cd0bf903042cb811c4644d052e040790a2c2cab2a8d49d8126886c9819e52a1cf5e60c3bfa0d04570356e518f11e437e86cdb832 0x2c73806f246423e0e583560b52eedb3509f446dcf5723e0afd187e4bc0991b05fe5cd9c720a8bdb342f3eb362d32b4b2d92a2a68abbe802de8913c151bd3d0d82b816f05ade835e53c3ff50bfd39bca56075bb02722ff625786b021e5b8829c4194ac9e9db52a283933aa351d3564e1a5000f33ed5033c6fde7d4b3187404306 0x69501bc7afba2d8ab546a4ec6cd426d18745fd18b40cf0a140c50095a737500ce84221d685fa8f2341558b522c44cad0fa83760dba134270775c82eca8ae4488b13eae75860dc1b1ddce8c6a7e4e58382cc1c1c7875faa115c828e03d78285b3aabd316806f475418b182aa5fad70920600611d5182c18bb1a1387c33258bff0) (l 0x4a125f347cb780ee550b392b88f5163d2091f500cc9383965004a008509f11392d5eb352bf09c478ed6f01dc1df6c151eb434f6fd5b01b5ce0bb3006055d0f3265c6147dd211992eaa9e95018950c2e8f58a19a1894c1a2508aa359f2038ed19070c1bf273f3929a8ad172659a95c4756d582a19e883bb19d88dac34facb2cfe 0xa6e00e4cbbb2d00b3f2998aee167e093a386bc978b179c173850cf441deb55c476fd4824423325d553d2a03325644922a98346b3342408f6634162eb5a2e4cb372ce0b0f1c479b542fb8b0ada300b9d82a519e59863febe619e883a037c507d558d44e04c2f0d351a6c62a8c29b9096435acbbc113299c84c705a80e48042d4 0x157981979433e6446d5ab1107a593f50e87c58b2098cc03ba11128743e2889f41ec57422265687d5290083d8b492fecde0d42ea67cb93b4a78caeccb096821ce9e959400318a55623395dcae528c0ed82425c714061e6d770b3f2a6f26ec99a2412848512dc042ce4b732a28bb15629b956af1aa31721acf0a7bb1edc6d27831 0x9d38c44d143436f0fb41b504578746500ce8513ef331578f34594d6ae4e20463a47bf05dad9ada6af1e64635410a4e2503189e6666bfd2e74ab6254595565351cb758131f94f093e35048d033ebd576574551cf4b3e09653571194b0f9b3c0ecee055c42d875946fd2119e2c9eba1287ba25e928ca398d5552898a024e5fd157 0x8b0944071a72b4bacaa0f2a2c8cdad56220f48584a2038d390789facf2b742222e7f41ec48204053269c86d0bf489d0d3c4fd92964d5fe1780ee680a097b609454daff653cbbc01e4a04fd6524f2b9aa8a6b2c277b64ea5aa878d3597532967f3c280de3d7dd16c578a4b06a4ecc8bd1d46ed1c740cf71ef1470dc8dc2574d44 0x167ee72904bf653cbbc01e4a0b0d6524fab9aa8a6b2c395b655c27f85f7162432d52088e258796829e591daf980de7c32ba82852b8ed0f8e2b3ad95d0964a57e14f862b8142db5c506356d2b2a68a8250b44bc37413c469c45dac1370475fd3631123b472dbca29ca2b292d65904a9b585aca4b972cf5d995bad6ab4da88985a 0xf5711f580d49d86239e819e1bac5fe406f54a598e9a5704a6c0851bcd56503b2a90a3e3a8249abc629ceb2b57e14ae5b2bb02020d418e4793815505f98024ab54dc86bbf1491d14e5254517aad1ea0f398024ab54dc86baf179c518b12ddb023afd4a9c5ca2a7bb1edc572787e89b8f3c2ae56b29d1cb47ad1aa912da1198aee 0xa2baf8753efa781285c9640835f5307db71c717e1750b9aec500b2aa88d04099597b951cf66e766e23824ab14358c90e66a0338e006b51c4c84d58d4196a2a8fa680d69445057d1283eb98d5140fa64a94a0c2e0e70df92a52830b8a07cf113a1a7e66a83bc26b95f1f3c53133335597f10388ae379f2d432ff6ab6255595167) (l 0xa09d0aca4a3aeb8ea74211f455d7ed436fe45460d001c703c508141650055c9500e530b843a5ad8d549401f8d2c20910a2f496203503632e5a81483594a9ac0135d053b9292ddce97e1682395bc73c212710a0f3982980b99f85a082213dca8e7a4c782450d55aa6e435ae09d802030035a291f7db52aeb708d722b6e9457084 0xf3003d033fb552cc78d1e772cedb1074c032caea90a6415dc63d35c9de511097e95b81f9c1d36d6b6e6d88be0a770f2c98d901cf108a265b5c5095d421b631565c75b1e847305d3576e1f9d7d2c4db86d688452ba97c891263641dc485073d9635dc74d4af64811acb983178d88794d4135a3af3ead56a3d63534c513b40cf19 0x594f22ec455b13b078d41de8051eb1a811a832a022806170e74e5c911ba14da3f7902596b588af3adbd014e0120a9dc43fe63888112e24a2c254ee9b40e7204a6c47eb724cb56b051ab6aaccdaca61842aea2cf005b76e5982894b76282542a02ab883cb8514b2a03b6a705542b2d2c30a03ac4c3a3db4515749af4652910bfa 0xfec4a247434f3e58fee798f42882e41e5bca57150e3e939474b831f0a233a544c3fd103400402a26e8b3ba7abfea3ee875b916122d5eb362cbd46c548a91acc8eb2bb0a38fe2e84b2aa8c7bb8240923cac55b19430e6e1472ce06351fcc10decc8040a484b2caaa76912098a989ac9cb831f0a2196672a8987da1fe8008015fe 0x8d993c6b6d2a86a8e3fca797a22caebe7a8cba8f20b1520b35aac11fcc812cc1bc44b6bb327cd224335832fec5556c066b065c1d6c6578d6995c1a886599daa26b8040d107400404b002ca63d6a0ee121b79085c4906d4065d41403d93fdb2f6f51e2a9c158316524740d4c32dd5d21454164cbbb92398b7041870149c197332 0x2e80c52800b8a1990ee5b8b9121e5d4581562be4071c083848a506171406a0060e2b2558ad115fe51974002869701fed98778ab4f53c3175f7845dd60cb99e2945f74ab90d8cd173559795c41e5d90ad2f1abc8a2d68fda598c0e6a30283ffa145532cbeb9933c5760ff2bccd115b95d31408d197407580d49d812a8b5a0678d 0x9bc457f96545401862de6102ac0ca182923a4a6b1cbfa28ab640a2ac8a6413a0a1c1df5012aca97e503a06b9c01fe80a95ca0a9e25c51d50f2b782a647702d526b59c568a22049d03a0e0efa0c6c256096fe344900ae63d113564bf270fc78dacd715c442f6d7e4673605933ae17c9ea2f6875d81611791331660d5bcb9a0ee2 0x651f1b9295560a5449332ee487c4a8b02ac10a922670890047c45481177149226708926453c8429e089dc4d74824297f40291accf900e2b9a41854bfa45d52633eebab59ac10a41a359472ea077d68018648ccdbf6226adc6ecde0d93d26336eb8af4ac3c2d52bcf6cac86cb0f85b99403cd5445d0c547cd471076d997338cc) (l 0x986a0187d4ac9475bcd658e5ac081c7c8b4179775035513a3256d43c60976adc60e0075c889e2f01dc04bd784f1702037acaf9e2af034f8e1b1e3a276950872974e318744cd717c860d471bed85bcfba2d857167609da067870af8295bb8bac5fe45efb2a46e91da41e909b229fd8862fe8dba74200f63503941950b95244ce2 0xdab71ca609398caa383d61451b3502617145818c8296407b1b5cd18ee558b76ac1aa6b24c6c88c95c2240a281a8c916bb5ae566a594d07f45d565b8d40ab154a228108211572b5d2cd0ba528d9af31d75977521e5dab5923b903680d400de9e073d5fd079d8da83849500eafc2bc01cb00df38324030bb5782d0164f01e32808 0x4ceb342a4af5a8d58ab1904aea5a0ac951587cd06aee6825ed1d359f13113cd3897f33d8c1baed4835730d643cbb5499d049e5367027e8a1a2c03de0f3a260b0409901e1714da498d916d6c8a8ebfa929acae182c6d50c6acb02cbfb16092a98e224e00e5b82d4034bf0af01dc01beb2c3d60d5071d797817f20d45cc3581e35 0x2a2692c823abcc559b36a44fae44da9242922ceafaeb22b9c2448bb04deb8dec21a26b94a6e1335e3756b098e5a2a07082a60f2038d401f70a3e7168bab70c523ed8a9b1d13b4b562717eee558af9904b356449540a2c1ac7141166820d207d76a9ecc093a65e24a093b39b90d78d2876d032a388226556d03640ba0c5839512 0xff2caa2a04430edec56f2d90cdbab440a07a3c685806375b2dd14c61fb4449c02c2cb913101628564806002a8bbaa8ba78a4d5e7bce0a595566955717f85e03b81e1f376973c501bdf0529744cd0e15c5fcd9aac520918d15b14906b8208ca323c8b575aa1d55e706aa28ec158a54569e3d75147ce2d121cf8aa51733acd2bd0 0xd203669e45aba09a423c630a8a0ae242bf42268848af061a83d75147f185451a417f442c326294e8b70e27ac615bd48802d235770eafc4941276756a9b90d78d287fd150701689781748182fe83ce030520176d7990e8f4f134ab0c8fc53a2dc14d48adad91491a8eb5ebf114eaf1cbb6156c2b8b3b2ee0b1a067d26af3e36a1 0x7ac14a890580bae1160a22a07fc5a21c05d28a83e33860c14beaa97af00619bf45441987c66ec18297d5c470f7905ecc02c6a78ac0647db0b34ace0cad5235993ba2d8b6d71a5add65c760a1ad211e3185451a02a28415b1852b9a4104ec911e0a140c2f322bc64e2d056c91a02a28c614ae69041397f5f50182780ade3c018 0x6715c2ee8b62db5c697fc066b820f599d66952b820f546a0550a5ad856b9570a24671d412f65f35603b10586cd64b83d402e2f58d97fc2469904e9870b299d5f8dacc71022270051107acd2aae2ff03b8f9870a0378e5a2a6ee4819e1f06320109448632103a0f55a5e234486329c1414a20373ab15f87bc3e2206e4bfc4acb) (l 0x7c7baa94803752d05648c8f899732a8458244c24448ad2af49fd28b452d2274ee675c83b5d4109b3a6ae50700ab84d5be44c9395eaec8bb7a8e1a446dac41ba1056f99a084108abd5db974d51bf61258d54861a83b9b5a88c0080200770534d5640b3475147486dba96837440a252023d1507c6e2a075815739ece592456c2c4 0x921b7538443ece01516f41f1166f2bee03c907e55900808038233784efaa9ce682ce91fa2be91dbbba0790382e8a6239ddd55640b2661a62c6a2ea5537156f8021b2b9942a190350bb3765272dbc091674a4564cc34554ea81dc771a826ff288633e919a56e9c634ebc2a619dc1014e44360815d21bf6ea085c2fa84d43e6dcd 0x18b578a81c21e6b0eed160880824f4b2c5bd24b464d14bdeae937a17725579c64ba02c2110aa29bad6ef5bc54c016c74c93d38c70d7a1505f34c5ed0f04e698677047571314950383492de82a492a1f2d301143378407046040bc8abde74e6b4592180933a4e6c0622a88ca2eeea6a49680416174addab318300f8932fb9742 0xbedd15064ae991e0369ddab78acc7792de6a600b63a6386bd4a55695ba619dc12550462d0981ced9fd54c21dd41a90756b0da66827ed2045fdc2c8580ac970c24a696ba718e3af4a8b9a49ebcde2b79298074cd241504462bd5ea81c3c049d6741188b0c00ba877d81178afbeaa980a10cab205893a071020123c033fa434586 0xa40a1d2934c33b8272b498908042a910a87047910ace4b7b55dae2b0d0022203dcae94b4b75058154acd2e6150c80092ba12100d40c1a4beb8df7a2cc6262bd4a7d1fc444af52990310b9fdc08b45900887943e6dcd7c7baa948b22b2b05b983ee889d542de9227b8acb86f86e3465906acc59384aead2e362a0ea32f3410683 0xc80c931b6990de6b7ba8b8e6a1760863b6be0a4de945a52ec062728c7a4d69dc13d59255123dd0b69923dc3d500cf6b2e2868710092e2f9c25f6ea24a843e3f5822d1646479c0425b5c4f1684718379c0d24150f407c945592154ce8100d42ec10c75d7bd4bbd71bd1618085d0481c7a970ad03539cd2bc431e8c9b524d68c5a 0x13a8047b9102f55be5663be945c797d43404fdab824ee8cba516618a5e22f829ca49dc52052694fa1e051529b73ceaf51a4b5e0543d022b44eb3ea8741118d257aa0a99e3677d256f0312cc8fce8133e853008b20402490efa5b9f388b23801160135c492a4238c1b3490543d16987c58d921540800733a735a2c300921b25cc 0xb5159fc2f040cbd541374cb614580a0bf92a40a5d2a37f3580c5150f029294fa1c10b689575e6f8a82cb8068780630040e4868b0c042e881dbed7e9554ea2584a6493b842b8f75f82afd2c6c92af917b685308bcce1ee438b132b240089626050bdc99d039be23d57358ce7cca57c868b0c042ea1f5427b3de41db7359eb44ab) (l 0x2902001ccfba6b59d565651cb782a647819255123dd01c4590bae0d45b57d2b249fd43443092952a9c1ab64a46605be145806c993451dc77aa8277314e0540cc662ec10c79d7cd49ed2ff5035cd1371bc466d8ca1d30c66d1a35d3b9431f7363b8ef552875c4c319b49dd1a357374dc5f01049c0452188993cb12a88c9bd66 0x2ae9dc9984536453d0127f77c4630440e42e883dbf57eb554d9255123dd01c4590bae1145b57dab240d1402c30ad30d934deea8b157b198bb09fd71bcc5d30e03149452ffad483d611180b070d44d3c08ddb1945ae2fae6e9e7ecf980d08a12a403c0cfa29a8863d6be8ba254694da54e855a4f6e340d10b6af5589d512e3859 0x5e3aa9909a095820159c2205454ab660a15c456a38962a93ea4d009f05871901afc28afa2c6f27331c5f42117290c34ca3d2b3456db1d48a0cd10a176945ae9f8ffca644b0e256ab5a692707dd7dd7a4a2d2e7457d4203b2c38e12874c2d090372d50a08f136a17a9c82b1fa443304a0d3074e31f75f557d1468d0f054e98722 0x7ba63febf2a52695ba999d5e27aaca81ae2d51ab57e503a02d6004ce0561689b022431138bd66c0ac420afb8e3a070464e2b3dade0a9927874e8952316a8417a9c82b272550b67247fd38c81d7e5471db11674d8719b8cee16c3abec650f052695ba5ce979a55e95da17ed7eb33057d28f400fb2148a7cb46439102440057168 0x51d945c6d191a80bd7308cd949160a19489f00a1261977a2be947a386824f16ac98ee0842c65750466c5ea5d282c210470c2c476110b02f901238b5cff95c55031e512b159731f7516ab7c211c5aed4b17aabfe33693ea3b2051c72942a0b0bbd717d144c1b664eaca458cc313f459d9982be9a6093ca4a430d4147a71903ae3 0x1c384714815191f872c659608422d53779b31593048b4e1e96201a584acefa1f9070f8c5ae2d5d59049dc573daa09f0735663cb0318249902b6d6d1342b7457d027ca4d2af4aed16768950bf4a3da51470d44e641b0f0ca0174e8a5b195083a893847113d5022048611f82ac4269495ca0e1f1cb0a85548bbaa8b562e56b7f1f 0x989a3ae9898637ea6603ab8de770acd18345fd1874e58438576a263350d0021f74012e601c8cd69e5d0394af11f45ae1c4e41016f0aad30745fd1774a9d0d1362840ff94eac381002b00453034a8de6b0387e0bd4b322a34afd2cb47855d22a8100496b8fe6c495daa81172e2a6305310281f8560963ca9922e020e11a03091c 0x4ad009390015299bd4c4364c9a19b8c466b3545a29cd8c2a0cc2c34e4c333b4c2d317462d2b3476d1c353374d76086446c04a04295ba093b8de021e0b6d0e3461d1835a506725bda3d523c017b846085469a099b9443ed0590c10918116f824ece41004261ecdca5255e9b0e3284b6f2b7d4acd8543206a17608643ec02a60e) (l 0xa5c6d20540c864104044f2a53699da6c3ac6618c5ad19a85d821925b062824e09296fb052b8de21696da35e8d5a366c8a4dc9f8649201c253093df828808573dc94b27b928485f00096e5287402798e59495d1e15748aa7fc2e9959494a88c7f945a472b00acd844ba5923a8a49587808c430844c3049e6f50813d2cacbc078 0x482396021f82d013039212988a2839937a192545ae823b087bfbaa18d3025418ab602de81c1f89c51a88c54c108652a2a0286a2378b88aa0758407a960751f82d260218cbd21717fc310804de865a2562b194430b8236e20271ecb693c30cc2a0643201f0aa5200382c15840eac1fac1685828a01cd6970d00107855d22a810 0xcc8f549c0b752028040c5e405f8f7b47d2e2b413c442acf5b3dfd1e684c0716609581d7d610a87e1a685a582b41ea303aed7e81ed4f89c3e64012a019da18ba269f745bab9862dc80a0709dd26f434d0cb736516b34bb78318c2fa986858cc32df462d68e0a520f41279e5404628551e960e1775010242c40c90944a7d0ccb60 0x9dd0d358220840399ed4d0d477d944c9a168150320cc5d821929b072971a0a2a26e37ec65e6ea6b19865ce8dba3668c9ad18ddae9e86c9c26027c1e340254033f67a50384e6867a0024795c2515110e02d66c3c80ae3a4e1851955718fc34d0263191cfab9956ba6a810f5dc582abf4027ba2dd685c696123ae83da697501ee7 0xf94acff8b43c8039051cfaa1902a23bf6fa9a28c4d1bb5760864b6c20a30b82ca5de88da5d68dfa99ff6a38688fa1232d363b32b14613430f6c148904477dafd1ee820d506d83433879d01a813da862e9c07e5829120efb5fa083405f7489a185cb757300e484a4fe93ba2d61b6869b9c2868861434a604d297a42e2ff882100 0x3c32b0193142a8071e9643a010bdad54310b4b89034094243b8005690ac06409033239311072ad2e0eff0843580221bd8ca37d9665bf2b4815032689d232cfaa830729b0e03602fa99ea080070980cc82d47e0b404c9a4ac29d1ec1984d25614650a595c2013fa1b68958acb7546c4873688ceab93fa10343e43790d618d708d 0x4555a1cbc3a2a7340122af1a7701483cea8c4c84d009fa586368e3bfead40a0207e375e660720d51685ee9b0ecaa04cd34033fa84893a32e994bce0891a5e68e5bd339a6e5634ee02b29154a742d607078d6814a2d2835321340e7437dcd945248034b28ede328ae052f34c5d11f46fd2ef41c1449ae22c804628b11a7228969 0x85469aa055ee5bcd8092ace88b04ae34956682a1900f81000e41ea2d1c420502a24b054321536d2834a6a68c2f698d5ae3780be799848e5ad18e7a3a6fc97fa04aec82c28d03e8656fe88a0d3ad18e7b998e3be20cabe602002114795c25750dd0fcb476d1bb466d17b45605ec2349c2725b030e4a5a3cb091447516140e0892))
(n (l 0x2d04dcaad02f6580ac9cc2150512c191526ade430bdfd710a026e024b1d30b4e327f6175361eec730eccb64982a79914612c96b23ad2ea84120502de2cb592f745b171e2ea616997a64e999a303897d7329a2a2e51d94d3218fd28594345dc24a56f9413dd52a764c5058420c1d32b66f53037fa59ad64b505825b23cd1fa64 0x91272a542af50358d8f400ea988160489394abdf35424dc013e5d04413700f4b610838ca0d14bd52cb2d1dd4862ec10c9ed8614c3d04d1f50aabb0263008c83ca6d0dd42961c23c9910246a0a8a2f26fea12f37554436890a0e7824185b228eaf0406e2c44092a26a0a6aa2212929c218ab366d4abacdd7007c24096d61a08c 0x1f50954cad34f5464b50ed82264714a6aaada06c58ea05dd2aca2b2710863aace3ba2d8c814b6149b0f2993a6969a1a69e8fab76ad72a032403a6159b2ace9411d0ce4e7008a3d87547c5049a436a4bc633609ad5d6e114947935653774cfd370083cf5fe978c09aca168d270912012099c790dc1d0156ffa6a056ed0602c08b 0x591080257b1830051ba96277c020e995d443750048a692ef3075c100c0005221c6ea369a4722888adf01b818bd4c4120b2d212211aa9e84862a2292910637514f02b6a04844190c21fce136a504f404d2cb508f0585d2c341190838ca7d04dc0ad06b50f648142c852f9ccc6f43c596c855098c099c90c32747e58915c6f2976 0x4cb57a965a8479c653ec24e68e9a9b72ac6ca64ed74a6c3f6602137728fca30ba045801ca2210243680b355528d845d05a4f6aaae10121108aace80c022fcc9b81ed39f7c10da08741656c1338120c98f68104de13591a4e1224692c9ff87406f50f648142c95358c137da8121b22542cb503576c08d4a56a8b5d6296e122428 0x159c095d08118002dd2990c238911e52ee482a374ca06b9116370843f75a08026fa8b9e2827b27063131844ed6151417086510820158c72e095e683861c5191e4ad52caa475ab287045129afecb7628a3e14aa1096016a868b7a489eb0ac8abc8617bfae416b5523a5194a4b5ca0a56582240b559041a22e10ca44e09b416417 0x10d14bc2001c01f69259ccbfd0874d0d3676048452934d7608655ec4aa15a899c0b34be4a109cd602198a73380708102d863907084ae09901482a3bf433fe0402cb512e013900d228c66696c8931aa99642b1ce7fca415fa41188826e150f45e4a68a8dd63a53374d7d20957608654ec46a103f75959a5701c1990e2a9c249bd 0x9ad9790121e4cf089f4389086070116a3b0a8249096a008b7685147c855481475a26b1a048a5502f0e806e823a8603e01c0234505140b14d1d893101d37b4d682ef4ceb1557a84dbd31aa450684ee118e2fb2e8034e7230606aa3a0a87a3835521136bc802f975b0121e4d402325b588d65055a5d2004c0335633d0feac60b0c) (l 0x554f44cf1dc1c8861fd0e808c2df5030ab40fd88d59e08c0e900808f452f0092f29a7b33132a0985a8a3330b835523be50690c098ad91f026355a8e80ed0e8a9b9c19889358c8d54cb20add42ce02187a1548a215fa495208007230013a2378460968c9cce66968a5f0ea20c2a1e801836c242d5912197be706ab654844d8830 0xf4d7d28e8a0a5f7a1c30c96e48b5e3d65258bd62a52101758c26b69d03811f10351d05ba3334f65399c00154b18e42570709274ee380cba38b0af409f4ad50cb0c46026724f6914b4c285401062eb9c147c52f08007026175a02b11f750035042c76e9049583d06404673b1595d821963b15a862a6b68ca25dee29bdba730cce 0x3b45e6838fe84424b13843a0302bad2941d0506c4ab010202c797411d42210c0da8123854950da155de414b0493128ade96207043ad401d3675bc8121f0051a28f81c2ef4a1d40e1b4176827ab1d90ac74c18af61d20710e2e110085916202ad0b3409f6eb0f8070bbd090c101cd41b4fe0b1c4f6dcb589b0ae877902418809 0x64ac22c680881b68ab330a8341e2070d70040ba8462c092b011a006d872a4141e21403000e1c04805ee947a81861a0ae8ba97a332aad1285a5114e120ccafa59da82ed0676c0404fa9c0f8070bdd19a7d01cd8114ab9c678163c60a19619880a74d9d14bf8644184cc8a39bac0d14d8dc923579158b15c4d331114b577cc4823 0x7385e701784b3213f9e2c666705380679508a22b4180612f8d43856325399c03852c2035038010d72c4090139b380709285a508b7b010cc0734ed4f83a859c038bccb199f519e4ac7387a2147c31d027d0b5432c33734a4d04da624ac059a297840038cf0107c6a076c58a606be7fc3220c2a1e811294934c37536f784905e51 0xae1ee6dab9e1fc40227b66c671c3a2f6d3e78c8072db158acb81eba817a2bd6194eda874bab33accca0102307b4e5d3a36a152374a7d0380ae9bda297ee582fa1a02fd39f7755f12496a050999cd8b429e9a2316000872a3e1508601c07c9478a9002614da81a8e833d0634042c03817b0ea0af600a118b000448c581256121d 0x755a1c0405fa6f6edabb4a97024d4044684dfd0c35d5533a8a2dd5352686158c14591667550a1c757a2dd19050699d5adfb1509ee340f222eda9644a57edce55c8c15233c440d47a3407016b9996475a80f26d8bb7297040bc1ad58cc622dd5f28c827b678e1d2d08a0dd45baa6daa8b33dc861002edc2355464015a54507a89 0x8251861480225ebf8c020b5b5ae1c69959d3a766815bb97a1f66116804a163855cf8a221969c5a75ec6aa576d48ac57b828a5fb629703874965e694a6e4670e069ba9746445134a819a896290e42c41491fa03f6964d0a1a002068a53547979a45fac3f9a85743ecc51e0017259dba1a1644680e01d2361dbad62004069328a6) (l 0x57d8b83acd8a1a232756c56a809f47935aba883823c65d29caf10a4c1d20082d6022c3a18d6bcd6aee11e47e9ce4ac74bde942c738f4ecd2af49754450700014d4bfd3824740c606840f6d50e7753ea49a9b01bf0f258b8c86b200935a874a967cca02b22de00883a5f180416b6b5c0e18da791856446445f8a39ad4bc0a4401 0x40723650f933c18bc2518e023c45e15be6f53911fa04b638552bf5460598bc0a4f8ddc0b5b5ae566c25879a65676e9e1a596d8ea1639c5a235429c86da1369b0e020e6d39749a5d94970f9e574b19df540650e900445047ec3e80c48978d05243e912cbc4baa52f6007c99e075a31781c0d1118c076e70aee2f80049b14c9d0f 0x41bf4699b95c420e91dfb4908bf8790688d6537a808a5daaf199a09fdeb852877b7c21f5aab6a9d512324dea57e959a8bb0b5b62b4c225e1c33340341ced6a884efd075c0e195b0319164233c95a28f432f0293ba370824a40e362810d14872162011fba2ec094b6780bd9781488cb01c6e1021a7211966700bdb2cb60370a9f 0x19ed5fa32726a340e86a59c0aa9670599d6921fff38a80a06070ccd3a34d87d5d8054676965a1fe849bfe284b86529355aacf4f40a4e2873a73e810a700c61d016b0ef5606940e1372ba891e1c05395e2c599ead0cb0d2e004ae1be28059cec95297857b014e15fa00ad5bb5668c8f02e4563271292957b045ee256e0acca265 0x259eba0e28080bd5e6bad29d94463641d91a6a29b05ea1c080014208169e5b6da946126cf96787ae0ca4504653af500d40f40b527b4ead417ca0d1136b497d26809679ed86812e32238d38aeb1c28b238c8df236d16fac3644ac481e2dcd7945a09434235c8d343eb895190aed2b7794506bd61a0fb14b9c946310a6c695929 0x1988202cca3c494848a092b032d6792b70874e9e34f67652e1a1966010e5ad78c9d172d757af666e72c5cecae1845d7570e2064021c0236d4d3877570e20642030e682a2284104dd65932d16d6b5cb85baba12e22bc028651141214f4d3df78453d082fb15849dba816a0ba06a943a506931ad1945a433aac64b0d43bb0ad89a 0x14f1d4234f8d3ef4a4d4174b01e214115519516842e640702bec8c23cb0e8a5010612df11923432a98ad741186c16a792c501886c820e937b2428b4568070d4dfdd4600e412d569734d7f2b8a288ba032d609f661339889e1a082b4651e94ba724f6828a097932230399880111e834c341fba59949b212cb5f66021251681ead 0x15a86e951a936b2ce67aeb8dfc5214f88c163b916a259804770f27ae951ad1b5af5ba953a556b0ba590f18a0aa8c9462908c145a020975aace679e9c83951817ae26b8700e6a6853608ba1c40c840231cce084b440604fcf2b0d354411b40e838707a9a1d9438819080c39a2a98bb86b5d1321970ae8ca538aaeb4dd98891413) (l 0x1ca1222627255e95baf20c28a6a460b3331558a86146020bcca5d12f60304bf296b6db038c48f1384a58fc1682b29f96c954b3195d0cdbd0becb3d29429d29b452e66523c23069aa598ca80801e133eaaf08660b40394b31953674b309f4207fc14da1c0802308669f9a7fe801fad70400394b38b424b745806e23bea0a804aa 0xd4834423305f4fb95e35129a772df579823efa6a486d14a74efb0beca9a9b2729b7b5fa808a8ba7038118a015d448f2c3df149280847381c0086b807a5d02300469c34751df8815a4f0e2b50c8ba1b85e9310b4b82364604aff2c2a6fa9644bc21800708af2a104c19851eb467be8fc93d6485568391c6f30900b86099a685a2 0x33798256fb0a49ed1abeea98fa028468a1a28eedc05120eada05c131652b1d4f95fb3341068b642c8131607d0566b7c342d658eb9a3335ef1497d2f8003575ab94d4033f31eb4b160c06c6e9d86a13eda8060eb90c71bcdedb0946457580caf5112c1492d000f307a5001702dd4a770dc290407659570b35764f505943a85cb3 0xe6263410f2b91f44b16329a483c211a59ac0849d02445921eb8a02073190928d317406546282c553c0002c451654ced34e8f59594a43c20fb64a8984588ef1fcac45cd09c6ee926466f9076522701fa53ef43151b6257908346b40bffa47cadb87d1075a5295c8be5a4a8eb66820d239b99af78a4bef1aac353001e02505d2cc 0x8c8422358eb9d2405323516195a34026545c08d7811ebca266cdea22956a4ba0335ce3836c75013c17828348ae4e6026370b394e44caaf01e001a3d553fb194d3b0067ed90aa4107d97d5c2e5550c1c556c316e7524d73349106560c80543d0127161e109d075e9159614660316d4e4b352d175c61a19d2cb54582a777ea1311 0x4be498ae16285d88a10a2a894240d09e0576b880a77915048556a60baf135c5d6ca50188d70aa04c00528b93a8b1a06e9958a9a5ba806432ca50188d66e04b6010014a284d92a430dc02c1077dd5a516c95b2d4e5d361e90542d4baa0eb88a88bca29c236316f1820bc943fd06d42673ca4ae854798428668a9a2ae80c5dd24e 0x2a4fa04f90815f7e350bb482fd3b457e9541fc2516d29218698b5ae37fd0b67ac08c8a5eaa0f3020541e1d6b7c29b800ed053ab40016cd4d6ce505159ca2af1b42d88d204d7a1b01ed5c159e2809148265452d8237ba8a1bb7237059cb8b322a4ba04f82c0b9f32d28a85a9854c514df85455db35553f0b34a35a6146252ed46 0x53911f41d70cc57df8d7e550bb4fddfc969a53537365368950b6234a15409a8ea0368280005102cb415720abc6d0b62348135e86c07d570567ca22452192d8d32d05ae56ec348ecc8464be576baeb387ea025755523ff8be576b26029e8a05b1c3fbb19f282ce7e36203f35c2794540cf0511cda2969660b09a7be54dc4bcb33) (l 0x9d5991446665859eace07a20a87a00000a3dc09068686332625d7799e09004189b0c1212c66aeda2b4e29da9ae09801930a97caed75558985b2d05d7d2388eb476b44c920bd28b55c2fb6a73a95881844d3a3ac09dd66afa4775a45699682c28a264aca43b72ae14e752b14bca296966d0fdf2a6e047d027de2576b4bab20aef 0xb7989019351466616bdc63debcc01a3239b82eea4d51a013147424e826fae0e0427a26ba71516d54fd739a9374883320150321e8590b121c4092c442b309899159e0c9a0289f00c00171ad2eb1848bdb60092cdcd269ed35b5546853055869e5995466873c738b0e20490eacc0d57df04c091a8fb0bba77eda4a33a980ab2032 0x630edaca622bc96632688d8024b37f46b5a85668531b9e3d30c5386cecb098667036352d4273134b386bfc5c3eb86b83304c5fcacf00ad45cc13a98e5e88830a87a12d44d2453af26bec0b3855093b5c7f08ff13aafe5bfd4122c46780028855a5c2607fa3268c5a3bb6a288890678326808a6a3b5a450cc2e3942761334a07f 0xa76a2507d71e48665aaacf3015c097045191a033269511103f38008268830a87a1642c487102404d1e495951937015cbd44c4d2acf0000c7ab4bdb2a128f68cfb6c298cb1360092ce1db6946d5a8d66a541c921099a2a867a130b9de391abb3c1c400cf0e39388091a0130664cea33ea5daf83d55f509d10788830a87a00003b 0x715a9d66e561e9a97bd74ab7904c0c86fa261ef5362a06a70dfd033d2a07c01b71424005a2a3369f1b6ea992a09888e0b532cdaab3c3d1282460055792282281273ca05665d898261c0635cc9149d4556bd012207a1a9c37b6640cf06f4caedc5321415d2eb6ebb6d404133df465d3601237ad4ab362a89d4ef896206b406241 0xdb6faa6683fe68a3a2ad2e4500050940142f4536f2888ca2accc215b80db7c91b1ae623e4eea340266bc18f57a6b813d135d4ca65a854d41483181c32b75553f013d012099b021aa166f5691c94fadf113012e60dedc58d22d95a95553f13fa204340263c58cc9b544859c14e1c1b6e2dbca652854c9946070c8f4008266c064 0xa52d74fa6b6b23ba950b413167f32b412ee253474842a19009027ead59d14440351dd4fa4e4f6552c23cc68689833772a5c9d54618a71a656a8c04bd9b8141d71c938a91804c5a0003f76e251d5446ab59c9404015aa94867eabb0320fd51bd442b6c8002aa54074b4d7b1ec2dfea9868f6a9a009b03dd4167e6a586a1baa199 0xd6143e28a3ca870bd3232d350b41333e43ca23069680acd2057600dfbd5b894601265604f402b3b8488d5caa9fab3615086b059dd4a6e754075433534e6e5501947a58810cc1a04605a1a3a12ee84a657bea0a83357aceca42f10d3d31b9140551e5426776a5968e5a3da4c948c28c0400267ede6082655360f00080df393d) (l 0x568eb1580dc6f2d0a19afb742812a999168454529da055c2cfdd9dd47d50f92580413d3f3669240d6b27a17c1a07cab9d6eb5b494d159dad5ab311fb44027b06a08a02cfcd72b51a77025c19553536b4cad9e17fa54534f15000a19abb732a6645a6cd2e50168d042e00ebffa8f6a263616a2570e55754042446e25d83b3a523 0x48a02cfd967b5ff5517d41fee956cd31568eb250b80168466c6b8de59986023f2814a32562d879e467ab96abd822879ae10aaaacf6bff2d66aca26695d2a03ada16865e9b5b782cf2a912654e62e95881334804660b466932884adcc0accf90c2fc727790d0098152d23e4e6aec9694f5acd4c8064219ff284a2f7c1d806cd30 0x5c01f56977311023095a4198560320d00982d0001b7a17ee98a19699586df602b75788e37ac488505d9f55433776ee520d5333975b34d95040f568e0602085ec4c6c0263bc8ded41172e5ffd6ea52f9262d656d93200b54cc8586d55ac5754612b142d68a776e9cb3d4342020cc9e950947b2ba5a412008032000ad15395ac1 0xa73344506b6fd59f571d540d60cfa52d009685ea866f6ddea99916937549894bf4a65010234845808222166c0671854194a3d0d48a066ada9c5a026a39b5ca9e7a3427f513547cb01242e204e13e9c8660b40158d04e2eb692eb5ae542a0642180268d084158aa32db046020859b0c614a3ad548a02cfed4e2da01402d473400 0x7cd8b8060e8de102e9ae646ad2a751c88ff06defe3485d25722579ae080d06ab207e0262d0e62d4a2274eb46b4bd7aa1232d9a74a45a4cd84e1da1bd16f2543b41351f74875c50d715409801914a89004d42338347e504a2d057e1c809ad2b5e28088aeab78a90ca092e8aa4515d5a0954337f6f0521553351910901975ab14 0x3005b38a5e156e15e4157cd9192344a0f258a312577aed2bbba89890952d5490b7dd8fb695d8d8b77018d70efd56865687706dfb32e09abc02bb29384b02fa6895ca56187d6a07a04ff8c19941a9cc813169a42e92ba3aac688324d6b529b49e19a67a0ac1900cc2a064219892da54f24aa21c4b9a898a482024b570a8b7d539 0x1814cae083d51aad1508094c306882dc82af9513479a1daa8f9c6886d10a9d6a7ba2078e3b3a03f606b6da11880c0b0c89add804d9dcfd86010eda21406f15972a86492fda08422c6547cdda97a55cf1615b03b527d55353cd41fe9f52394c4e754cf488de1956c277a1c251540ce11024a89df2844785162bfc2f040c74df3 0xdcc3b32d80291a4202cb0058183cd22df055140ec48581404994041a80d55330447640a023165ac34518c5fd996ce29456265a6c7fec089c8ab4175006490759682211a83be13fc58e948723ec9c32060f3159330843c00df2c073af951bd44d194b90452c9791aee5d70841eae14ae097c841da1473a0ca452bd636e8c1a20b) (l 0x5652103aaa45885ec0472697646ba1c0cda7c88b120e0190e0b3110ab74135d0eba285d2171c3c27fa0c03e236e026ba1c1bca0f994a7c80f2ba090f0300103d06410cb9a3083ff582019ec0a09245536db054735207f681814078126895c8571aa5539a1f4b8c508990ae4515401001123d0e131c9bc5c92bc9044249476242 0x21f2ca12060501e01cec358ce8b5a4159c4c32b71b2f174a595b41609174b867107edb2b11896c56729d0652b7029d72b6726c95c6a5cb1e6a8fa27a6c3da7c82cc7caaf2ca60009b74e0d5121f3fd99a09fb0c92496c8590c68faa35538d04d05f5201e0935594034ec550753fd50b486cd4111226780aca49b65c544e4d721 0x887658a92e541a8c03b0f23c05135642c40110eca199e265d69c738022c1959e904d033dac044190fd19e2f58081eb6c322b48fd04c02275a46248d9081b85932938a899f19b6820dda39ee3ca90e8181cf4dc5c8b622e343cd51f45368e5251539d50b48ed4e3584183c009d0743210088adaf204336826e1d8091f222c301 0xb527b29daa4247820fd78ce51211a1daa89a52860ec051550047600483216207c9fa12dbc96a6e921a4d2929a9f6d94b2239d24a40059eb20c2a7cba903b0f200fc75b2d3882699b762a4b95f08c013682481177a47db37247a3de92ba3d6ac632060f34b748fd51f7d5544e8a3ac4f7626c954fb473a454226cccde2cf1e628 0xb910601874db2255a4ce840bcaaaf891246d21832938a8aed1f352ad03079a85db000924ad09aad81b70b4c57124e1601bb115f13d601457c2b9caa0db92241bb21884d117bda28f9a956a11f5ba5c89173a6496aa3e6e01440b644ab45c532808141d189c97d2d8098a5f39a0a48d7a286486347d285ae282ffb2a9249e93a 0xea7088aaf6865c80939c56c9a863acf1e92c4281256c4998a856c20ca4c6d049022ef1ff499d1fb43a2c858910a048021820f8380245e03001155125e190680a37e8cf098d0601fa011b3f081df8298c80456820397a0a380766ced1803e58609b89020b492d50b497d14bc0c068140223239d14a554ae0b4c927408cf95ba64 0x9fbe8a82449b896d40c500b5daf2021590140182856d154bb7025758a2ee4b200e5408049e82848108890b5cc7afe9b9a37e81aa7e7a82401328a17fd00257b18300528a91bf818081144a9eae4e70753cf504802301145ce08acba002b9e28a91bf18bc85d257452f3cc1420c0305b11f45029f2aa26a5ba27e827b4ae08028 0xa0051294510044472f614220ece491c03a01d00556d40d17dda38800e02c97aca58a9a83015a08281834056155c0450ec049eb2f9591c9201d0fe85411bf0d002050a7514f531d1537e7fa1d04eb4220c86b0c214e0a69605e88e050cb0d8400285e72c8ea2b4105030011418748025a285e16495a0c01050304834045069668) (l 0x1551751f857a00ec6eb70f92ec84280a4d711ca3d54f452f6158edd6514b395a473b79538d4ef45bd16b45dd80e040bd54b506526dc32d2b9406541d70c047b5f0f3b7d425dda7a9952d954a85ca1aaa08b8b2d50a572161f700a5b4c7d7696fd841ae1966303f4c024ec756ba75a2e2cabbea06b8aa85c0bb6a75c482529eb2 0x9a6d42e527343752cca7d11d0d4dc62648ed50a8478c95c4690b4c6c36e5d4081fc0c09f01b81585509b4a1daad42ed1e3547d00017319516f85b6201892c83b5ac0214804f20f11c00e50ec049ef28a0291d9ef2b87642140e23a3ba8181ac2bdfc4beea8ec41aa89203dac3a1f0500158ec381eeab329600c00d1ce29359aa 0x17c538a83e37156c2daca92244802ce143d1298f3547eb45c02227f0420afb8ac2d6ffc51e930eb455345004bd62f74e85544226cb29c2e02c14085425555d5d3577d57355fd88131cd8e01113f86bc82d6c3057024daf8a7aef18d28abd120b62348135e86c1e205ca124e686ea5994fba1a889b8c4c14123b992fa58510140 0xf90c075ea00a804bb570a4cf70070add2241a90ee32a06780f67a694fa01052f4b879866abeaf1a8fecf803f40a5520af6ac3a1e10b558376a6ad1084abb5cd00154a39286aed2b2835493f06363d786679ed900f36d028bb0cda25b9160107c45434f71459a80d70943d48b4b152c97f844793a8ddb6da8668ee955b38176d7 0xb6de51711b2a95e68c201341094b15416d324161b395b7945c46caa579a308af106c8025f401925ead241f6f02a38ea7bb6f2a8db6f3af5b8c434cf6ad55e74b35181c617c2b487522d033f1a528b520afeac5ae17ab1a906aafa2978087843143302d561d11f966d505a908456d799c28ec7c88b0c0487daaa51c93f0849594 0x5d8d85539a004a94f00406ecd1bb6552b5f1a5b10848f643b1f24876e2c376032009b5f1ec96c5d82f6aa2e3b38dad84242dace54aa3e4300c93b45067d46db7945c0b8cf72db50d95f44bd443fdaa8040193e427f781533ec73d1c753dd10d33dab54b3547b43ad98f748f712964105505f47b2101adc55b1440008c9031751 0xd593567d1f3c5c6ff99b16401c900170a18ba6ac9ab3e9ffe846a47b83252bdb1842c025410fd0f014783a90059e9ade03d8043cd4cdd8555f72774add4454339f00ae820a596e3ea7339abba4229112d622c8fa95001706e91aa90ad08c5d61d9513e85173884d3615beab16d05a54c6323c4a36ebc1d96f2be490d3dded94a 0x604007efe6c1149b452146d8adcb111ede297ac9ab8d45c1c82234a3173895d50b598fbe03b21f5f5aa2842345c247a06223374c5bc148a5e8c94e8a37700115cd367d74d59b4617cf97fc7e8a8962914bd16d5c6a2e32f529d4c0aa43f81e0593567d573406ffb14b80bbc2d24ab80e4800b86d9d5b2f1d5f0409e1db5cb575))
(n (l 0x4bd2dfd001702bb502f1149b455b48fb72d74d593567d04dd57dc6047ab856e3517072088d4af85cedb9895dab9542d59b564d59f598fb7961f48a112c5445e05c6be1430045c247a3c6a11a1d6cbadb792b6620821525b6b1787451e8900018acf4c2127d033d4bd192cf5dc004367c1300d4b88bc167a1280003429055451c 0xca43dc18b80fc85ee1094e0b06755bfcaae29d89f2486c93ba50454b952cb2c345e62cec5541f20e1011e22936b9c410cb21798bc02a9b14223da685d601241258d496073d45900dbf96257089be019652084b18bc120923644b49194bd2dfcb3db4d04d459000396decce36ee52f4b7f491086d180bd59e3367d8b9e16c5101 0x74e4d2ec8d743824203001190b028084db4f35382eab7c88b13bb98c582e6cea799632a13b8f2608640084db47a259d2e0065b8b029fcd3ba5efd4585f48d9b87208cb0e8262b104f4306321958b52ad52b43ed28b520b4ead9a297906229968686581e124c32f541555af5165716753ccb18505147024ca420305836fa3a580 0xba025202986a5ad8c373623d1004b7b72eba17f150e95a6929dbd8c1802930d014b5b1811eaeb5ba145d600901a34a49784d24dc996cd5576ed5117c50b8ca554cd18c6fde2d524b7d59f51b59f00fecc834a701e04822c94d8ac2b06540225283a5f7aa002e0b76ec949e1b01a2caf2020c19004e81d4f01f2180c4b811e028 0x9705cf5295fa2a002e02fb678fe15001708c1242d6cb4e25da66dd8a9484902b65a712ed336f73e03152e42774605a35b676150b3c9008009dc79252ea439c2c85dd98c5c75638c08cfd487cbb2111c56f7c21fb46566ccf1fc2a002e0817a5c3ceee55ff4339f0106949b77aa9bb38a55f5c5f2e751c5ff1ffa90836b42a994 0x496a97f1004bdbf5522deef5bb152cdb5118c4c74e06983a095a4c1a4b54bf88025bd762a5edfaa916f7c0d9f4bbad340349159dbc56445ba725cc2d2be013ba32cf711a318a424c74b2035f4acb6740f35d3433dbd7805692a9fa53ede4af8a5af4054afb985a222e150d4d75032a3553193947d67c047b720f298c289faa80 0x5e640c3940082b8f97b424894b8431feaa31e162d154221502ff1a88fffcd99e185d007cbfddd5ab749fe95dacc38680cd36d04dffc4b5dc7d9e0987abaeaf1ab204faefa49992b39adda5f6b8bffe2ff0a800b82dba912cf809b7442151104179a9594eb5d545007243fd62228df15c130e20098ece5feeba638847412b4983 0xf4fff3c01a02348d4afd090d1fe25ad70000bca5f154e35cbadf1842a7da2a08f4160a22f4015252a180af66c21c74602b41db7925014f7418308bf25dc035470030c955187aad6ebc32004285a3d1643f4678519a00400e6989a04384ed090c648b11965a53690fa320705a283f4a16964ab60c29f2d22592ae48b94acb8ff5) (l 0x5bef8eb798ea8343b5dc8a8ef9e8a735c3423518bd79d4914c5d5bf6864ac3c8b1179d159f776381bb7167698b187ba52e6581a8040f47e8680102dfa4198ba636810e03a3c21260690b4996acb23551c091ed0b03d2d142a154d17916daf42431523235b377351377663550f4380021e84303218a9192ab2ca3039cb0d6ed5b 0x4eb460ea8899b265c1dae510c81e8c2139d0f01c25b0020104ac3280d21e9ca20101dad29d80180088615326b102408bfc61bc732e939d73951196421d9004c7b786fa9a5a81ca3805e01ea833262dbbf69aa40223060dcba0bc0207a4b83e979df586695a061c643a883e4fd19e1e04e34b0d20ec30ed6942691e01906c2610 0xa5e39842f7078520be680de023d1040b36400542b1a5d6f94a723d233cb5c0c3d5113cd4e74bc267dbcf610b83a84a68c400540f4b1146160f93f467878062f49d572d327456fbcc7a3f4340080c9d22fd70ddcd42d52370d51119e932357ad5f77e604e4c3d213395480bddbcb0a4c1d42c73091dd00d2285ef579d5f3533e 0x61c5e4702a2d9942f29f96f5c0528081e81625c1f449d59d407d969a4578c84f3483361256ac3655ca250c0cc1318cfff3812b3a2bf0c05683e6f30a096024999eb39ae9a626b8be52b9ea50b3e02cd001427541189804541c8f4852ac6ac40074badf2975c33caa20c3c9cea79bbd372885229c094cbad55c217062b7e9a361 0x8b601190eb360740175650017031b58cd5fb529524e7c05ba92b9ff8f39406442850054d056115115245429d162cf2d4e35432c3e5d6f8c39544df402f2bd98da00527bb85606b0581e974291eb5c0a85e8a46e1ca541601c0bd87500244600a23d308f401600a5a0c095008432d8b1e8b00c874f76a26c5ac00104f29d148c0 0x54c8f34340424e016424e7c063a5aef00bfc7a4a6c29cd79d3ffccad57b45e4cfa20cd4540dc5f19e41287a5b6dc0a42d3621980aa96a858abc6838b2fa4815b2300740954cb4d2c85aed905801ca8f85431c010b3d7b163100541a150d0288ef991e300ced012c9446bb6aa6a0ea56aae6a8e8d8539aefa5a6950ad81d03467 0xf096d59eb1d95a0ac0c7eb25a97ead3bcaa914016586aa85aa71a0f1164c4d77b652759e5e8061ec4153fdc489a7035d1e9601004fb6b65013792c54074dcf13516f85b64804f2c480dd90076b0f1009bb16b003a51c99d58dacc940c5545e24440004d0e54d4886e5a502940b58c193a9ebf51570620b8c2b0288dfaa647ab9 0xc27a3565b586d627532d3ffc8a11805946b5c2942854012d7d9da4abfeb469a6a0ae6d2864abf6948802683b2818caeb0fbd12ca4088063914326d3459764202800b096536582fba18b9e781a8088b2c1cd4d850c1532d5177a1522832be691ab075ec96cb5fb0065a5af4aa3c29c831759096180a9acabde84818163b5a4798) (l 0x4ebcf2abdb6c29bcac1eb19ac56b1ba9c6a6da92c1686ca24aeb496ad65f59ad417f55fe45c2e10711d440a8765030dc50d158ad4db534d5c367360748a1c88fa462c2d7e672070c18decb4003989da00db87012bab0883b20940a3055e1d75942002f50e39004401160aa0a3b2de15a8aec8a0c6fe07b1360745027c076f528 0xbe2112ad00112cb44908d40f38c5e354e97960929aeaeea09b8e629e96600df50a45183d637584d417cf3190a020e90abfb6ca9beab9eb8be1baa73ad1a6faa2e00276a8d608bbdf3d8dd8bf0137d5d458620b547b34ba9566ab6a2643a8eed501df716d0bc5af1aa256ad7b8728501037e672070c1cdecb40187280801e59f 0xc4a1d2b0fa9e6a75ad2c3688af0a0a17955e9423385439561b53bd4e758585d9b008058e051c504005ea7208b39bd02f52a2b266114381538d596135004b5998a09914010883209212003039808b5d784412935643104430edfe4016492c80285a756cd7011c4751d329240880f1e15b52fe07b03ca813e22840a31af4144e80 0x960a12246a6622320900e6a28025ac13ecede51959b6e0539958ad4ff536d5035c5f9ccc43e562f5a3894574ea0c6dbe3018ac96eacb8aa8bda8a05f142339143c562753dd4f353ed790816aa0a0971c9638a862a460d9d38d43b54f353bd4f75c4135e54142f4abda8f8a080a3015bf406d007505d0a0226848958acead48a1 0x9a54432c869012fa01120942021c72020543c50add0834946061c77ce1cd6567db8558cd507574d1ab5a5c3f56b75abd6bb5a1d69353fd62f7a75f617b3013451cebd8291491400d925aee3504c8a1ca2daba1fc0008221a0968492aa0286237140e6a43a568182178956381e759684900564d011418e4d1d47e04651991fa9 0x995a95c4713af52352105928ecb5a00b9512a78504450d60e11a9fe4bfab66c02c06412811a3126dd3a601ebfc88e26404fd7f5601579d50749a002e04f818960798e6c2b46dc4ab4b80b2dad16b4baca6b2fbd42fc4a6c3f62bd99143a14405637542d5036658cd5d746ac25aed51960b5f30a5be1961a4d8e405adce01e940 0x2b093fca5131943b2966bbf22a8182208d60fa4111c31900108543f0132402d025514039c66d2b4edc6a74a882ac76828010bee80a87b42bb68d588b5fa0a17f56055805209410146626f00cd01f62e1c99687e58828f8c356beb89aa24465626bc035f5fc107009febd69ace26ac1a100fb31adf54de226cb3845aa9356088d 0x8c2f8b2ec4b203f028c2e958cd010ed40262cb1b2e1523042a24009858a1e2952dd101c82720040d93e44bd5a4876d33eca9d5d77165018d89af5bc10d6bdb955a5d5634eb500df764d3ece630b9e010d53bd68c140085ff578d1ab216c7425480f8a09ba958c596865f59ad50f58fde8bd49544d027d90d5176c4441850099e) (l 0xc2c6cb8d7d610a89025e99356f0d2c022d490ed1e3475d5df7185348612e46a9ae5834fad56abee21adbad4ef1486170152b18b2d022ab25acceb39aa2ef45ea8aa368285eb46acc5b3d006e93010c0e90a8fb73a9daa3213838baec6b203f028c02d7165b8548c120c5969af8a57a9c838a5da2b4bad46a87ac7ef45ea4aa26 0xb6858a814637deeab543536614f85de4119e28116c24d63194110a26fc86458602183d168e182682798f8a15abb8e880069ffe9b7004c6941a5caa3f09000b25ea6123253d17ab2ce623ab29aa46a93ba2629b726cc0d14fd05d853ea6b0098caaf1ae02ed54e416651f14bb7564f59cd6a35abd3d50bbdbeb15430960c50098 0x6e612080b18aa0474542a7bb4a9c84c9f826c28cd4cbc5075732a8c2aba960fed017b882306048a81e9bf34c054d0b881a27ca80553fe5867ff9a45f3416d44f4540c5c163fe269bc9a8809c953000f6bb54bd231776402266026e252a99a4d1a0d3450958ac887d4afb253c95244462cb433dad0ea95bd2cb683472127c980a 0xd855cc1a066691e7d61168701aeb7ee9080c0175e8b190f3267526fda7a933e0f201079a5b757c0f41608625c44c96ad23102cceb490a800fc181a1b0d537598d1683f2ea504dc90049665a08e53d144c56835a3d53354edf95921a80a9a2190f4011cd206194a3cd5405f12d2cc0303236f560aa58655a290d0ce32c588ed37 0x5fc1c28534d6127d08869dab8f490c25afa808ae0a961a1dad75d0ed00099942f29f91d40c14040f40b0ad25c1f423026ab33aa76a9baa7eb8b09201c809b60a52020029eaa9bb058230ce0a94212cb97f3bcd042f8557798408368146991466a65f283ab99546157d4b08068896bc2572e197d7b83d0620c2c2a16dd5bb405 0x3b8c04422e92234921008ae17c0347389dad77d361630b618c8094a379b42166820d51e8513140608855568383c60bc0609469d43852009c477715f9591011418463f0726b2a647808c81ce3314159cd5235a354b585d1ab6fb5e75354745a386e977182661c49b0b175240d9a9f0a3339a0b3ba2201ab5808829a5d070a49f4 0x68383c648406002bd6510646c50126508a508c3348bb48f4a7f8b9e83ae16004506390c8f19ab0322867368b5c374bb8cc3b122d0342115547e1ffe7379a8264805a370ba9a0b49faad0eaadaabe810a6102531efb97d4df1463e0f906e91ce01d251c5c30fb9296b7d530911830178cfe858dfd827e3939ac04414d69cf5925 0xa010f64551460a4410be112d6c4f722046cd9548c10a89011464d004170a06f3eb360404e4a996f26c40094432c6e35bbd417fbe53f95bad68b46173e35a3d55f556d56340955cf72e562f46aee5c4d6474045654cd860ecd9780e4b7780630821668054424a3d1042edb9e298a5bbcdadff8d00f427175c061c624b745e1d45) (l 0x6ab2ed829dc442a0d15349f2a0154ff865ad86dee9a40976201a5f00fc10701fd378cb1005563730563746af25c6d64f4445850102d40c6557718332b255033a9673ab66523009920228843c65c388c2a9d0b8869383e673caa239011ea51f90a7fab49ad1eb25a30b80ab1aabeab3a052ae9a19e5ea12c668d5e0b8ba2bae48 0x2125f1c0b6de97c1ecb2a53512628024a8a80a9aab0552c36a7533dad4024e6964d1514b89326a785a9800d168d4f92a22a501dbd146dfe93aa69027d64d026e8205462aa9154c8a30546dea44a304dd0352d0d7eb65ad3e845a69027d657f42509170c6ea49a6976f1a8d57355bd577596d19268d8e81ca7eeed4a22bc6948b 0xb026d378291d32cca3f415acd6d75b3d6db59ad39e357a2031b9bab29a356002b9babe6a48bea0339a009156b3e8aaa945148991462d7b30254616a2d5190134b7b85e3208090d0afe86645a2d0d96b6ba502fac0683f23610ab36564f46afe5ccd04dc5c5f8b92a92011292cc9a357ada6ac1aaf6822ad56af7accea08bca62 0x483715228bfe8341f8220aae74ac2312b2fa35601aba1b8c064ecbd62ae9600944468ee2f874406b447705228e18260d07e672acb68d5b9fbce200957ed5495ac959d68d63d410f70d2d2561d67356562d18549004828b6124ad8955090683f004135ce154460565746ac01573b50c43e0e56cbd72d544865af3947e552a389a 0xf65e2c948234a5193b18277b98ad2c0dd144e09a59423c8af440735c304f9740eb95095248d2c359749db921008341f99dab31a356022ba3a7ffee4a4808a0cea642b2daeb3dac06b4ac9a0b28c6a8d064ee31455d2c9314b28975a95703c613335c01413e417a2037a320ebe30cc1405043dc34be7135fab1eac5ab26b3baa2 0xdc5dd55d3d0190e3ba0a8e5b7181da06ec4b77d3fc46c19577954354b05bc2b4c0f579f51ed1489bed53346fd7b02b03d50f97ff516eeda108bca3a5bc171c6e601d6d76f516d3bf778528fa15769e62b85b19b832993aa9bb95d04e5d5badddd492d23347850dbc7cdcf9484d2374d6d5235a4d69774251914050c54ef69605 0x7a5e262752c04814cd1404e433e057805f555155c9958ad1b55253a0c5ca9e8f3ac069082ce83331b6dd1d5135391db66b431e85ab1a33f59b02c5011066e6eba3a0ea4b032f688a572090f0342b7da32b44f7a1ae3888e0c5a28f1d01eab2f10be983ddf14650f50196fabeea9128b20a9c5727c81e1bcd189b82e0d80a06ab 0xce1187630fa07261812d06f06ac28c2b1ba382ff0e3d4efde6008efa42a00513046adc4897bd20033744e91e5a52a410622311504992199aae3888662bb2a061a99825785ba0d1fe10089d106cf20c1770535a1883cefe6a0936b423e9f5c53661a998e86895e35ef07c2a3d60b931585822c9a9e46ab56b09ab190b05aedeb8) (l 0xca82c00b0fab5a053452468be913058a80a68f8510b818ed417d3a340b575e19462cca04814110cc4b5041b409c5ebd4a3188b5a7934840a672a53c1298b09608080ec74b4af44dd06b5dad14c4b55a5f86528f2b504df285c51402771b71e570b68b785571f6958fd1c945634a34a36e820a29513a11b6284401140b3631355 0x699c3a898b19933a00db21ae239aa29a8aef10ad16bcf60a51bbda028dac68aa2023bcd9572d35380a000e497a55da04e2cd8fc0f61460c4028b5a5674847dd173571d02861a5675ea4e4998eae832fc129608002b5a3eeae3a0005321941975a5cc580de1941372cb5b74b40258dda08289d08fa402d7433b4529142d7ac4eb 0x95e29594d1dd4d848a31a8ce967efaf68a51bc5a428fac543fbb5e515044ae3d30871038eba08a5095a5c2342280f12ddae218cd7950581c75d04688a5095a1e28a11006f5228166c626657d29e62b50f4b5a1889d00a1641d57dd5cb9788589ec94a378351d5e155246a260bac1700e8bc9a38a8b68493ba0225097537f4e5d 0xbd5ac2ce6e8fcea3faa4ea5a000367a87ac4bd655255c9e15824f7ee196ba20113ac4841808ced14a450ba6b25ac86bca96b5e913a770a91a8146af6e44fd1db4b84680cbe3d31da72b5af489d38c5ed95215028d4ed4a7ca32b8393481595d991e151ad29219e0e2384e02fd48d61802f310bd2734e7d56b427875115968771 0xa93ab8f162ca4c7a68535fbc216064a5a6726a93c7aa88012c9a22ac5ab1eaf1a3da68d0055c1db467e4e1844c34bc6b29ad310f41ce8c85840157076d19f9386bc50a9a40386630d0b36bc6b4c43d14964657c0a66aacde9b0e3d505a63cc2934efd58b4b365ff93531396a77215ce17925009c27bc575f4a39b1c2f243a906 0x5d0081668301ba2ca06715d01a1b341809dd4a0301d8f412576a35e028da1a18205cf267103da0eefeccd06012766a02dd90890dd47778d473eec0a576b63a8efb2daf568a6d3eec7818b6a5b216431ba68faa7001904b59e72a09f2abe3cb2e68a9529f445f51cd4180f11cd3c8090f7d8752c660008059a8e6b55bf5f4a52a 0xaea67d3f0550df2d2c8183b39ba8288f58641c6a960028dbee78a46339568f79b50cd115f02f380b859eb49bb2ae58a43a8cec6bcd2806a97a826725721979b803a8e2df2078591b31a06215c9e55dc29f4fb56264b1a07cd19bdd89729500148454e3b1c5cd236715b1e92c106bcb2fca56a7c6ac67901218081016e93c671 0x114d5b4c132bb12219b89e6a90ff0800ecc6127421f462d65f5f2d0487924605886664c955cf50e224ab97943baf4c68497502f2a08df895e1edea6ae0c571d9520f22186e0457d60984d012f17f80cb74358911004e8982356d95d89d0cdc9cb73e91e5a523054820f87184992199aae388bd4049508a9095f5826137c4bc40) (l 0x79f54d141361da940858cf3c0bfd10a49989e203ab19e490c68d049021a141b6a53a99a80ea252d0432b23edc3f0b8e032e1dacc42537424c89e594938ee68037422c1c2dfb39d50195734c971ac06f4878fa4002df40191f4fc552cee1b912d48b74f58b6d96701210cc615d9154dbd09413e6d5f3de715305d9972d529410 0x332454800b3d06139e6ab8750243c8dc369458a01431a12a55a94eac69c2aa8a1d5520831fd52dd4dd6d85af068eb350fca04055609d1788c848b1f21800f0966b55bb6291cad168a7d12a6cb19873b57076264867d0211523e8a1be445b7886651c24082ecb9348b19f41fa35d094a05080d0609e25817d048106a37a1565dc 0x28ec2475324366d55848248751e4f6b0219326ddfea4162da51505ab497ad05021eea09e846ac63295ea59a42d4ecf42944dfdd24b5a5ddad69b5fad14db7d496bb7705cdd5e7445e99530d2497a5503953a504c8c488940fd0caccfae4d2ec8d742528148b1f200dfc470be97331278de694b4cdeba456bb5adde9940d54e54 0x3a9dc55b1d6cb77352fb411525545357a346fd5912d69b6bd7a5c2346b88a1748bcb261111eb4a5c684f12d230123c3a01a3c8912cc0162181b694541574ac2069cfa6124753255564dd888b0430457a4024b4af5afd6e5ed8566a1a39bdd09d6bc155965163e417d43c00de5e2add7f80f752cd2169013112228336c379f541 0x5989001095c009e0faca9e6b6bbbb2983a0a2930a0535e5a4d30c610d76f54a09aa7ea09dcfa4795014d75586295b086b7442df34e98f0752a092a7ca09918b16810581213eea9be9c0900058b3d6264d3b08012c012d0e99468100ca1635c5e1979b084250858207cf89e4e98f040659646006f685750a9eaa73a19f4aab801 0x4316cd9d0224b475d0410240350c44e75c407281b55724626484af91014012355a3aed25811e05132d71115a02175f5423462273afaa7b740752535d045286dd2e11a114078991d7d538818865001d31fdc407281b55722a499212bc280240f92c43e8317964ead408f028cbbaf40c1d36d72374f54ef7615f8a9273e1405230 0x42f11af1d804053d8940425dea01409bd1df48332fdacd19faae7a8400b21f5402bd003d64f4307028856efebd7284b5fbb1a889458cfb0a42db6b6fbd52ef0ab80c3d1cd42e6eca4d69c698da4d2f5aa0b2a84a09e8a7da9ee9c8ced6ba71162420080162274461ba51470f58bd6aa82ac968144275b6dddd4c2d2655c9d055 0x5888f0409148573f41c55135642c40110ecd71cb2f6d5cacdc504eb577c550d36d5077b155195ca409a2704ea76d00b1cf497f75091a88f704fa7822ab3c0091fc758ba12b0cd0d4e3082d8da682789f60ba40a3e9d3163330f4e31171f73f551549d55075468a5e8527da2f3ac5d91480714d0604a78c76d13c4eb9974d60e0) (l 0xe144d0104815ed8881203c588226628c5a89a87ec509c7de01514d46bfd75ed95644429620a8c129827b749e08ac80394428121da89e2c80390088766b8e59235ee5620fed2afd008198a3f28cbf1b0cebc47df45350c9a7edd74814601290f6aa183c66a06ba3aa36bc991a719cb99ba22a94a512fbcab12f143b6900831c57 0xa91b12a16a98a2503f44f13b6810d0a1599640209620a8c229827bb49e38b7dae3eb83ab8003586b76a51a872782e2d9ba4082400c3343b3d375a09806bdc2b83adf6b8facf0f062606781dee768587e866aa89a29a8fb03db2a96ae46a0946bc0a999a020faf6ca2503f43fe9380489db4086850acca0eac812910a0fd21da4 0x578be0b37a80245e82240e8acfc12a2daceeb4cee144814bf5aa2e8a64d3bc7f1287e84a221a4e143d51b5640882081205bae7ebcc509ca409a2704ea3b51cb1c6310d43c1f0a9e09cfd041058699a1a9cb3d3085e7713d4d7d95d2051ffcbce1c9d033fb8501e0957019bae1684f6ebdcaba7a09808a522b7fae4697fe92a3e 0x9166054cd5056a5405bed299ddaa15b4c02d7bb5518e3f20036e5240e26bd599ba69a29d423b69f755554fda6d3e808680f0aba62b41a451a36a74448c00eaa7a846bdd2b4c51f4d05f8d54664d0b75b0768a7ac2f74b08e826a1b51bdca91829941370153959fd68f845d2d48a0480ca112bcf480008574a5229b629200101 0xd5cdd2a57be57635436af7bc52d0feecc2a99eaaae16e8ee96aa8ab54a120d2e3559a50bac32a59ab8bbc00b270cad1604af90bedad26bf81ec28c533776537ad2110a8b051b1c5d001c32ae7a2567ca3450ac79045082500374d53435e9d0b86a6825a0ff066925a961b6d60c1378080ba425708a542916a036ce0356ab7bb5 0x23400712a031522575b9defd4137d6544424b43ffadbeb4dac1cc6a096d6ec0ca99b58a33abab85ba7ba6a956bdf284eaa9a8d3ccd2146f845e2034b108a656b63a006bbc34b5ebd2a95b30b86b6a05c1db1522535b8def558381542654cfbe554942405acd6ad44408438bdc2e9ca73011da8b96941ac5397566c5a515c4d86 0x7289133a93c620014085d6eb5cbde314d7d0a94ae54efb8ce6b5492107a2f2f402f02c11e93a0c4ef140a3b9a142f20a2922a5c637a468bfcc0a432b0e282072378950317cb5f796965fc0f614629fabd2a9940a034dc974f53483f0900b4f58ca2225784ba019a5faab63b38a348bd21db40a1646b359776ccfe712b3e85827 0xcf5d0204166ce3783160ffc8ad23353c689119ea8e58726751000a1c6b60c23d0adfe96029d06259c69025bec280fb9f030008d0c5c0cde7009e4e80a399a4d3b8da580b2206a4eaf4610162284d02112c0f1365a15e12866046f3804dccd6bd4bffefd444ea3d1b0e354d8d2215b055374af5190b86deaaebb9f16aefe856b4))
(n (l 0x5c2dd9dd4d4b157874fbd9214a7c4556542d58094b24257106cdbf582d50f4622885fdaa6c0a3e2948a45ea686eaaa6c6be3a58285c373683e31406475f0d42c5561485006242a77945f0d7b550f1008e4a9d095b1889e70e4b1a3d4048e28ea1f3b3e0606c0bb1a897fb12c1da42ea79c5c2347a8091c5036a04d4013a22a74 0x1a990c5bd21f0c12510f06eb0aa391f24a19ba7bca2ab599ba000a4b656ce115016e34c7c950c955e530d2c690f46c09005868120bc423012581430cc9a70280223e2a8ca129b34cd25b7d29f2155d5c8f915000e96f26a4218a96abfe28f2b901b0241bdab2faae2a08c483750f50b2ab6a7251918fbd55a531360f62914d75 0xf5b34ccb95f31435540b5855f55fba846d202ddea4858240d02016435e2138a1a5eb90c01a0586550fc240098096008e4f5610001d60ba22d134e5935950110c43570a810bfd1404d8436a4837f537775a56165ffc850942536709a88babbcb29cad3791d065c2f28add6a0f96a1a2ac0bf9a978b0d2f94a19aabeab2dfafcc 0xa05005e20858905e8ec6f32bb02b88bf306a64316f487c3049441a5a19bb1a0039951a7a020a37caaf105d11d29b7ae52b85ad969c7afe6ca4a170e7d68d07f7975ffdda5502d05f7175b3859425f55fca88846deeacebaa5daf9ca1baac6af2310216c891868a48c01439215e8eb6800e5d57a470a66a9c3afd685c397507f7 0x13c105139aad01229db021a1481bc48674535774bf5f49466ce1d7a099b0e757645010ed5675996002ed937ae301229ba04204206f10535737d15f494040ac1e23e8d8738a13e9abdbab328897cb224c68240450048bad5bd5954b60262ae96c0c1bd05788abea5dad06f9eab2280a18b595d1a8a8225180b01090383bc129c1 0x58ca2b435094591547adef466703fa11e80d6ca2f14e308657f5c0ec78c1fd6385560909ddf497d55e2941304b46bdddd79b7d75063c2510d8234badbafd65115837a05d9d6c5fc4667469c662f66ec8ab52f96a32612f8cde529c12b43f46ba129dc291ea0c2b410513c78cc15f595f0d5a54a41381f4ebe021593655176d80 0xf6d5e2049a3908c027292facaa26daf4ab292914417dc8d7277da55bd76566bc527745e058b1945685e358538c21d258b35c0502875a47b2a0c7facb91809976f1847bce0337934642444bad14df694c413361d22ed6a72b26adcba2f5ea898ca32f8e80826c238b54d3412141b0216b5ae1499d179e929976029eb03fbd0180 0x931804fe94daac24ad2401d828ea7ec541396f2b3a8300114556091ead15bc53b387aeab1a4d3bc1a09a06b16ac7b47a95157a74ebb72f22a022212b3efbcafc6ae2bd2f76b4992a090114506a7dc0a70104f993def715440ac1e1409dfd55f51f50aa40e5355e9d32acfbaab82b0990bc2fd61202fbe888ad21c7df5d42421d) (l 0x3c66282789d7059b6126b04120243017884a6ce2659688d7ce8b2ba8104015e20a6e6e8b41f9b82fb4a731ccde49457e26009cc4bf3ef2ae6afd6beda1609000b98a12f86bc996bd42c94b2aa865be2e2a1b99ae5a80fbaa232ae4a58a1ad84a42db6242003b20c74280ac26d045155c07a0938e629b7dd5020472176d800828 0xed1be98602f1815abd1c64253125e306467294eab2c2f86a4e01e2b415b5a4d78c534e920fecc253aacb46934a2fa14b3efaf28adbbb5834ec5e7b8a4533463011af2c6c01df81405f7d0b1bdafc2af8e998ad0e91685a1201f9b8a88f64c0138bec33b3679c2f6e55d14bfff6d4e604846e6eb9dae6a88c0800a6138ee83025 0xb90280152831a7fcf26c37a223fa0d5280d797f238c048e89230835421a8d85eab650b8d4906a8435bda5a171fc071fed047409517ff46bd2a804e8d0fe8354a035e5fc8e30123a24d913fe1b1802748a0a0094dbb87fb41835a1728ef61ad3a37555d5abe7a0421af842d10118ec05a12e80e9ffd05f6a63edb02e877a91f1 0xb9f5cb9f22d46a23201f3e550c1c938b904034c0e010807501e82da04a1011b6db480301092111f6a606da91c58a3cd30ca4b55293a34421aabcbf903fae300e3427488d7b7a00e1416ddd29410d0b3fb984f44b3e45a85007c01245111a000330ab03004202554c1001a6c0ba14680e9eddb6908c589238eb4c31950399a2e4 0x5b29f5d1c112a8b907c1cd6977b3645dfa960cd827421db69007b60a44cde0df3d217d34307113154fd25ea0808e742fd0ef63bd8f362c553007404a02124720e986a221a7a1bbae9100c2aec0814086352809a0854ab98bfc0216027b8e021a0210808e34446438d8b1093a91d4c8fb4c3097c74c4e4fa542217818a10d050a 0xbdd6b96e338f5e454854a34484405a6db41c141e2c3438170417d11449265500a66814688bcd38636721c9a17e152cbcd2ff626d0abec17b7583b520dccc25ffd61bd0d922e5d2a24de808682d5017af453fad4914726c3c23f44cd185d7310b439d8b974a8930c5766b16a82d06a8642c178fc83062a2542a2238ade2f4a07 0x5d214219dfc871b360ad851ad1342088862d04348449a6a09a83694c55a20241d81b616d92f495d7cb4fad8a7604d0273aa1b6d47f553087751824d10dccb5d82050ba3043ba0909a24e750fb189d42e8c1036c3ba7cb4d11a00402338dbccd0cc76f9182d49764a6cb82c2e80720ddf195e54261b5aa04010ce44fa157d8af7 0x3640815e3f69b22d2e9b2040121b20fe962d63748b18e16d7c01e082c240c9af66cd82b615ee8411145ba20244d8db490d18df5d8b36660c422a1bfba640a01612fb2222377684b750281bdbab5241275beaab64bb5550f98656e2a445d2934d51e66813ad9d14b22350dbd0620c5198eaea2255c5f9f8038d27e04db81bbadc) (l 0x5d83b49b748c95d6981d952d09081bee4799a26a81608c8874383264c0803c3e0040841f02c6232b8c70618bd5e364090a2f0dfc5b2c2c45569aa00129257491def142acba01886b632dc11e16f25178047f41202446dd4324a6a458c70cec63b72a2324a95e3f68780dfc9b2515b916513ab941c0102f6ade492a5118242e69 0x384a3b5f8050157dfaa49ba21d6d08c8741e082c24084f5b34e9d2a06889aab7541884ff05079b640cc44ba28dcd123c4fcf89e2ab64c6819abce49adf51323ad4661d50e1d45665edba9374222e909317f999a22a1e04f6e8c50882ef4ca677f7ea0621dd5118dfdd8d356612621860e506931a82f929b34152c2bbdeb88763 0x75a183d486643d1294ba002a0408b8db422499abd0e199cbd1d21374a62071ce12c412ad100e0225a22f473aa9ba508dd0a1de11b9b6e0628144025824ac2dd4cd344d082221b742e53c40f514d1e0eaedf810d4ad43f52fd64f2953e7516df19617d0e038b2684e13f80080a02afbf5011fc2db6b8855ed780a1c2c412da3c1 0x20952a3a29795c51fbf4478c687a6989a4920486668e486bf88a139304ccef708442521af60e3dbf1f05e831741c3860912c4498e4dcd9f4e3268088c82717faa71e147e3d34924570ccde4b942189a5d0125e8e70556391c34e52d2bdc5c082763ad24bc1466696eb8be1560612ed4d3535d80e0ad8e740370301f3baee54a4 0xba3cc5ff498282a3625d717e2483d59909fe6a1f00c44907ab3393e459e24de4d819f423c23e7960cd0ccc63cd81349fd8ef522c630929f6e40256893f146ec691e0d2d1e0526fc4d18a10a6d0054ce055f75b8c528d124a53e0aebbd062eb8470c22c12221c8119f4e3283013174121acacfaa0e48d3135721248127381c9c2 0x9b12eaa0b0b59579d4211b97343ba8c1268b420888e1fe056d44d92d766519a045c25a921eb5be9a4534b43d4af04543329f48d18677b30fb8601d3e790303c105f3c1197dcdd118058d734383020401117e43a0f0416820427ae0c4cd394e4d5728cd13421c3efa22e8029ba34b7420d41b5ab14a1303881115462b46374e4c 0x2e38e8d13ee74e9354fa21e1276ae4579cca04ab443c3a4fe8a5e4349aa0b0b79578f801c04878dcca5d719342e040e1342988ba74c8255a209fd14bd50585abcac504481c6881a86b6f4ea92a11ba006677cc3b24ea458c655e84718a40b01962ff05019959b0469b3a51ec81a2288680ecc7fa97eaabb1d3ee5c0b364a96a5 0xaaf044499adbd63fd45944aa0b0b5cd2bc1110448c419408b575c3d69c16fa523a3246c6abc7cb49e9129f30a677a5daa1bc7aace91f615de6cb08e9b7a52ec83a15690e88b3014bdfb41206084232948b18ce64bd2b7663d84b49b70cd87a40851e75a253ce558d3e8a553bd01d63a7dce9d3e897247da52eb8c9a01f17349a) (l 0x93b40716fb5b6e2ff008163ca5f991360cd7a9d62a072d024015720d1209ecafd0f7638247daac87a052b088d9475011602546e6db818a05134c95a669394171a2684111113a3d6e1844f69e0f078b53a589d941b002b3044df948f9a547353cd8db668000f4549ad50585abc897c01e022e4acf9453ed063c26605505858f5 0x3aa823a20ddcbb11fed22f456a64106aafaa57808f052f94b603554ae32d0e5c232680f569e07c50aa94807893f64dd943796e11500fa0100b5529949e35d0e00605da3310c6dc287269098da8601e082f96668d25484650c1a03d1aa5a34045f8f401121680d00fed64dd548e238fe8454a4b27881c72bc150cc7f6a1f0466f 0x178241163b1d03651de9e614df9cae2385da1a00201fb26ec2bb266ca9b2be86b6a830007c9bb41352417a4aa670efafa1341b4b986f3d70079abe7aab3ad2a1c10207d0a6372fc1108d56ea519a23d477c10389e6a8f8e7eaa8f0115167b4e2e247f2fe465a92e96bb096aa40415edd2a508ca1e5a9201090f135696bb296c9 0x1c1ccb0e8d19a699155e0dabe81cf8da49bf514b0ccb439b6a604edc68704740d927a9805177a95cc10f00aa9480782e9008b8129bca8032686343642e23a04ca3a49a2f12ca8fb7f80c843bd028586950a8e63ab348ef4741e004aaa09bf435b05154d67d1e9a9b4a3bd2f049a011e058e84c845339f41b49347a0b71926852 0xeaa86fa0c6804a45014ac41441fd08c94f6d81f529f4163c0a2c84543fa525811608b575f99e6809e253b92a415066276820266b7d87c0375c6f0392feadb6e422ff8913f427b4ced2ae387528135968f53be548fc75167d52207332b6ef5c85b3be983a616822b0f6caba0e2a98cfa07029cc6da2e90300103a70082000c9cd 0x6fa9d0a8958d58f5fa410168f7a11d684010b92a5020111df010cd1184498542b00187c3f8bb0d30375c6f54be2ffe6b9a3421b439ad0212c9042f33cc844a93469a00ebd2ea9cb711da758c15c7aeb11a9cc37de69a2cd02b5b242e14fe1d5abe4232b913f5a54a87907853f8756af9439b72284b2f18700674f923c1c57bcb 0xb6914e493457893e4a8f739d719781d9852175ac21be831a01094517a4ab18d5167d09a39c66917beaa27109bec2aa1dcdf408945648fc454a5b5c65e052175ad3ef2831a010ecd8989ba8eb0403aaf7d484d1e01ea8117c65fea277125418fe5fc88b505f688b1731698ea07e5bed881cb199cdb29ec7804652b0a207897f40 0x25fd01bf5441be8680080c6a3be0219a12601a558c698254980430887a4844d039f5c6680107548bad392075f41b4a26d413fb5502e7803a20061f1649ddf0b84da20c731681f81bbe3aaa5f297c19780a6f9d6060680db436f0044d1f0aa7a80852b08c200cfe2ec34e3ed4c7533d3e071b8df19210b958d58f63adbf901c26) (l 0xfecbbb306a07e05635754e971b7d039639f2a5c5be8f4151588340080bade7782c0a809f4e44acfe0780781441190a84af9a543d02c34a8544304a908c9a03f5a237c77b6925c6c6ae7d040eac9a2a1a54a97058a9d04af05a049c3c4bfa18a01bde844da8c24bd5a4939d8ef7dc5251148ecc5d6c846950aaa72fda5170621e 0x9ecb1b2bee080826a0f284aa54d71849a1cb946125ead249cec77bee29288a47662eb6234f318d8b83101bd5c06fa0c6a5c7a0cd0938a352ac6309040018e9cb9dc55b15e809a02eb444649dd8cd2cf56905f7a112ec4dafa14d63697b8a5e0a4934922492eb48550600e88a96fc2ba9804063564438cb51df6893171f6a63b2 0x7344291aa36bf7a3b7274a684b1aa9b467a9aec45b2ce8465eeb443cf662d1df96b4c5d31b4441550919b90814bad51dac47c4a3c03d5f1985a899fcbf862683ea33ea7484141139eebc929db343e3335afc2a5f3cd18ea3be3921cfe359f0b12e66492507afc7c2a6b258b9a1f1c49a716a97a698ec70e2ff23919a94a481a9 0x2ff5a21eba33316420ba844bf0aa8f1e92864d018d91b6a81a7007444f50444d172a0f839fccb21ea6dab4bcf9a7a697daa1a91ba2234d0d01f00e28da5ce97fb1d13427a8fe3008ac1a6a8b3e84d119db488c5b4e17c6bf12a684f57c77e1ad7b8c340a42f134697dbf12c0df81e0037839a03c3a9fc2b069b8deb1699a1180 0xfbd4998b5100956683d987662d26dd3ddf9075427d939427554f93d50068f031363a73fca9f73ec0807043c0c6db891fcbf8646846af292259541803e25f9d6fc00cd5a606a8aa0c01d13e75bf03c1fdd01bc1ed088392b957cea49aa707f3b05417d58dd4f44293aa18edd3425ad54da35d913537d97367dd31f4c8d89365bd 0x2bfb4e13a48714dd08fce5019a1196800fc57f35614c12a4cc227d0856f548da40ceaa8c1f152f4d0a802425402236d1d39433076e3340080c6d31f5e5c40ae65503e8ba274e8ba07c58343c046a97fb854fa0e8e9a1aa7a98040c0662cde81a83718baeaf3aa9924e2315699db35ecd3b366c63a03780643196949cb443174 0x11d1845eae5abeaa7832b3077684cb7d2eb4ce40f6aa5e093f44cf33e057eb406f09152bd417f5b5927635d8fb4a523f6142dd0b546a06fc19a2509ba555b422a9dd0f1b3636b418f18a6e856eacc84cd1d0b14444152ea91fa850d599d6201337542155a6669c0ba1652d3e83ef4c5d2c09d68e48784461ad84bb3e0ac1b4b0 0x80c1a9e9a559a1203fa1967974f02403fb27e8efd098d3ad32598576dcc8062cc6e849a39fc99a5a1a7bda84e1809e45d18a36a39f39eaa4559832e9e5be83860cd2bc0397a415b6020bef40856d54939684e8c7914aed34b555e0d3c19d598cc2132eb4ce40f6aa5f9f2917a68e875da3051d14f51d43c17d43bb745cd801fd) (l 0xa557e14c0557640b40aee6458eacc115127a3082401e068e7850bc9838ed1175b28f67403c54bc6335b434f098e7642dd7d431d4bf523f71505f19490c55a84286a0c80868c237574d1dd854d5f503ae10ed3ca3b405e67b4a17efc4afe685ea2a6e8c4750f01934f42e5b9d2adcd3256915da796d129d8621d6006e518c539e 0x20cba780242a4ea65a82f8488869ac3efaec4b286c79b22e868a5a6c66bab438236343351d19a6459eb448c4007c90d7dfa07f0325417d35d09f6b23da830180858dd18a56a39ef1a0c9586598ac76a0ba368485f6ab1ced158694d67403cf4d52f6314efa35152047a1967974f16642773208f5521faae45d0a13eb12cc2cb4 0xd207574d0eb436f19250b4e9d1a4921c84b0d3d009965d4e51f7a3968247abbd0033da586b0695374dd0825c9addbf2a99deb56adba162c0799806f2aea05abda42172c0872be99085336fc007bb32ca9ab5ea7fa01686ea721971c6a588a0211a0560304c2cfab5686abd6ab9d4668b5d5659a24eb003729f4acf5a60254971 0x8f8940c3ab4eac9bd020cd26eadf4af038607d8942aacc28aa1bbba46841111c3e1578c5a031f056e801e8c54b66058995980c68e7849ada4224f51dfae8509f589a64b30bad690184214dd55755a601351df6e841200d1cfd9d641d92b44bf113635c7df55c342333bcd3d0c1472dbd09517349b218f4fdd0485568a2567863 0x52492eda47b0100150829aeda040925ee28c4e7fe824e70556390a021da0560f16cd5bf570d0b9603583572d0c164cd910ed45db6db5805ec60cffd2ff41e16c5b743ad3574d6d4d9235820018021d6d07a0e39b1a03004d62343ad4510c7aa427ad46b36742350cb2cb8ef406f0ef52a0efc3a68edad325985d6abc1cb548ee 0x97fab309337b49a709107444365192996f502d64d5db4236ddc34ff95546c43450fd69e431ab9681014d8cd0fb6c3433ea900f13f6d01a6ee865c7fa18681084c79d5985eeae3ad10aedb7103c9406cec0aafc25f8a6d12dc4576b50020e17aaed73259841224c03557593da9658d473c21b36f4a7e25587573d08e97d0cd43c 0x1e0e0878d5796164a3a565bf4c3d31356ad711dba2e1aba6d3cd19d271a1e06f8c6677c6730e80d382d8727963fd841f4f6adda206894329b4069db992cc66840d4474d9d1c1082888d5d373300de77d8cd3a54e00adead1fcbf8aa683c373573da27440d1e18204a1f16c32b4c5de9185bb689a1084458eb5002029d35aac6 0x72048cb8e8870b182d86a836824249155a588722b3c456afba21eb098889a021ba86606efa8b936da111097ad573adb0023a31669a94ab7004d73a6a503c9f349a70203e6b6ee3c74669a64b3155e0d75a24acb323abb6c6726e807b7acbbb24eca5ab36fecbe9a882ad4a1293dec91b28efd01280f07a4b7698ba206883a7f) (l 0x8288dd37f690d11b48e4498828a022fa29934f9988aa70e809e0a3b5d603cb8158aa46ea683874ded013c147688ba03078638f53447459970224de838cb80390665266cabb18a8b3f7433648d6b4e9460f0abb28148bb0a7934f6da8bfc081c7a4c03c38c5a757bd08d417090cc0fdf59446d1121790e5660dd911150e119aa5 0xb47249a3e4d1d333486d13013178d8bfce3d38347808c45b48688fafa14e6e97b74094397401536d13c39749c042a6da01869cfdb17f8edc3c318da9a150344599f331649bd0529949e35d1381283cb21cf70e31c8470968392335167e5ed8b8392a876a391f4535af4a3269c042448d210477d85318995f7a43b511948e4498 0x9b6b15820e8bfb1606c7b071962cecf2b481e44c423f466d12b48c1370585d0847eab2fe973730ea99a9b1260d5aea28ddfce02d54825686c40c4a56612702ed661271be049b3ec9e81dac1248223dd3b74dcc9ec08b6c51ad843dd422cfc0592dda887f7029116921d33323adf00cd33344a26836d7c9385d7486d23f443d97 0x744842e9d4f30cba966711d1cf1a2312384c5164ace53a0ca404d8b1b4817e4c4ea399ae0bd0308189ebd430289a8cc680c029821e7d72aa03cf57c84d72aace403ea62a08d0c75be023a46201a40bf1031314585b43cc1074fddc00dd81b42fd6f807eabfe196ea8110036b168406eb7c7f5286c3baa615781096a25b521920 0x9cd04dc84135ab5ea460169c7376ab3a83f8062baf3c0708ba0fba315d530660103e033a063e25290dd10eb042c65d1d320116baa36f941395b4009378029163c0804406e9f0608608b1824fd427f124ad6b1d3a01662026e3ba581702abc2f8b8c02c10834a090a9051d76924c05b53620628ac0298272a83edaf8d421b9dc2 0x525a027d8529ba0c7c9aa43eb4fcd5c342ac9b750861831c8920906b177b7913109147e6dc48195044e9973a81a46016ae1a09b837a06279d66036155d9a16f46c8e9118a64342422e83ee569f5411002908ec14ae4c77d5487d6993a7e6ae1bf3a936ea10c3063912550260d102a0653588227913129053798b9d40e85d5b74 0xc3806154fc611634547ea4549f4874d760879d32f504d56f507ffcc882d00a52a43f34fed5434035084db808661291809ab96e062cad1c0b8aaec8eb19604dfe6f217e122911d3f74e39bf49b7c355d32ccbad08d2300f571d56b4362062c280098543875e93c0ea9126a844d7b5911aa4cc15ae5a5df950f54a7d2007f32200 0xc2206d346f641eaa437b539d1b0cc2132ab5a8d012bb68ed9a7523023518f3e0ba69c7416f07336886c9f16b3c6d03a2ead2da26e800d8c75db88233569b54151d4d54bc4fd3d08b8d268181105d1c5476f148eabb3a46468f3aaf6fc42734b7b620c3a0001706c2adaabedd2aa83f2a7e7c4c680f681808f67bd6190e1d3a2d) (l 0x25d021e08f76a018a0348c48409042206f6329380a10ed1a5a8d30dc597db700619ada8d10f423d79c11122231a17412bfcdc47ad0256b10997503f68f5ad16c2da51ece7a71cebb50ed3fb516f6683f8f4ce1a7e9263b49360c639013167d520bda42834cea06b06934f81aefa8e7a4604e8bcb4be89db7229849a240344e2b 0x6d343539d5cb574d9cf463a874b9b41fcc3ae545c0b9084cf2047e5a1c569b06c6f55066c27636a47369fa498ed28b8b4183009047b46aad2f6c0142ac9c5f2e8116818a036d62d0821d6f80b22e4658dbb32f226210885b4d0d4e74a3d5cb46374d07f5104dce39d762ff0093780290e6a0619404022125441e56c164141e6c 0x85b4cdd28f673d41fd441370cc3875ea2e278d500525a09b113f552f6842275af89563787c0760244d5e94bab600923bab43f304011ead2e840ec4d5be04774374763a849fa60917089fa9b158c246081109b274ede4318c5f0300a5a524d9028058e2f9740ab08b40c501a1ea0877b837c11b754088a105917264843a81fb61 0x676a3498a86b443d6f811e9949a84ed0442104d134ba6a742a5ed46b2fa061a8d81805380609d724d5608110f40101e6a8f9188e39d74c3b50e2fb107503f6b45b0b699ba686a13b39ed43a83f8c847171da48beac89cad80283ccba047a06280d4c559ca1ad10f423d14e26743c6ada489189c5f71b705d15e712b026d882fc 0x4415b62135521a1a6fec2fa4db957bc1ccfa21ad9a0b6b262ce943ae23935a71d07bc62cf3b416a0fed4ed01a3be818b88135b6826e0257ed1fb3569481fb4504c3a25514d506619d25d6c00e001a822ded88067c193364333e9358bfa032d94a5f5bc0e6a06020328221266ae5e00491dd5a0220a0f308f40c501ae006f60 0x8eb9d189507f9414657bd11d920115430342360e8f55609b036237a06697fb9f18523adf7246052050e9aa02a9d49ae7bd592fb52553a6749b7b8b01ec9a7fca60e811a0326a8f3d09aeb9380221e17d189fa426aa43674dfd85f40c000a034dfda31060bf11388a42b7dd821fb400e056d874c414c0d8a99427d1e7a135d727 0xbf292d4b116a0001702dd5c82720d88fe821b9f2044450053a15606286d0148ebbd19149b70cc24234ce52529e95f742699d88b691d0cc0005ba57a201038cf8aa1581f5b0748a867b99cc81748eea47a0184a475ce93431368318949b7010aba1376e02890740b02e5943e5465983b9f1e44c471887482d29f7f455db6bad4 0x81fa6185ba1563234a8a5f062c8b5488803eadd18151713f4ae3356928d9abf0b41b503d3b17a19813013efdc5f816b539532619263181fa16e8d2a49781da81611856b566c5fe060455a8b6a3d4ce5755100968cd60b4863c1d8babe171c755aa038226bda497451e441f984495e0484fb5b4d5e757bd1056da057b9f171da4))
(n (l 0x930dcdc64d0a0c7ae0e0b52db41223506e8841b4674198381b56e6596cc2b635b1d759c7b16a20da202091719884a37ac6578881335f9820da022106d12544474c906d095096a231c5fc88d5a6a94d5c648ec3e5f480891d89ab070d5ad1122231c5f22083693013edba727fcaa86cc06333bc03417c2ed63f56976eb53850c6 0xd260a11c6015a028825e3005a8652a84fcba51cccfca4a3580220010d9f1160d40f4cef41b49804ab44375b0c681fa297bf2928dba575cdd8244003f101f54a35a65e174339d06deb7bad67915a83a6d587f7063b2d293953207e857621cfdab06925f498283cc2ed0cc422f893adbc2ac7c00e0ec0da9804d5a55a846d6681e 0x1791fad522902822557859d8bd17e139545e935925ec4ed09b496c2791a05c5fe1d7176b47ae76d3ba00066682c2994d0b81c694986a2c4682ba37aa39e0c6c0810a441ded253487d20504608044361aedeffca1b6866c0eed88ac4ad71d8e9008032d2bec56dd50d52111d2ab5daece915b592ff8a0b17ed978b912ad423503 0x6b5fb46f58bfc3005a97fdc8c00071a71875d29b17ef3ab456b33b0ee981ad26b9fb49ed41b3decf9a31b2bad5430c12a97ad14157c53d7782915b6888e1bf107241b6af9a9b2db6a29df5ec75a573a4875ddec25ef45bda1d4ac45f0184bbe8667613344aa0510a0aca06dacc10b405db8de522b6d21058c1ef07b5671d0dad 0xb416d72a71d2dbcfad1ba91839ac568261b1031c74715b583ba1f187be4492a9ca1d9acec975fcb40915d8a53121679e9fba60680cae156ed627784030f195b56d2a3341acbfdb8882234b52306f470d40c70518d95d6ef0522b6d01b280add50ec114827112baadf0f6c703b7fa123924e50a767637012a8be59416f44e3302 0x8eda3b29d80a94688c9478ef688a43548ec4f6bb344a06ce3eb56837434f74afad5548cc2130dbd4c205b5eaf46a106ae7a0186c40c75d1d55b021080619c94c04a03b5e2f44ae23a2fb6b6ae5a3a2f56adbeaa41cd42a4763b143db1f9ba82a27a0f116d2db4914bf130d0a7a50350dd9bc1b2760147004c0db695c44111a7 0x86de5e6d82a91849ac9686c40c79dc0d77da2b444e3a7b7a75a574795ec5761c27f8f0b3f3b155414c12a8eac9cd5113509bbd25f518d4676d9dafd7a55a4f4c36c00e3237bc71084dd17cda8c0619c80426d405487ce3257688a4088ca983e7503d0188d6c56d7cbd22843a1b10341feb6d8b554574dec19adf63f40330d421 0x8d6d701e173f0fdd2290894878d4c42402029941ba56041680148024906b6027f4882a401508921b783c092124c130d801d86a71d41bd4a8f7abcea461368f6b3f2a8048f6ca61b0424d6151ddb73696db0948a48329f9421c06da87cef88022822913a21223dbd8b2980a5006077850a4eeba82202994aa4af34c3095087201) (l 0x68886de1cdd49aa61c47259177a3d69a683fd8ebd6ad0fb486afbacb69a1a6668ca461568feb1aa3e363644da84cc955e02a5e00421d81399828d11368ffd3e74a4066c1972bbcaf3b55d8f1fdb1b6aa1e76045b4d146abc05b7a1a389c3e120a109c4a3d723404ced0dbc854c42637eb35d8abd5aaf7a656a461468fabb1902 0xbcd1ef6c85337507f013474870ae3ad54d230af688da474e3a977ae5a734805a157b02fd395b9329289315e6569048548926dc81c7404f800c09a874f9d8d5136a36418006192abc054bc00843b02733051a226d203a7def688a4066c1972bbddaab5078ec71aa879d84d112abc05bba1a3a889c3e1210a04a5d1af598185ae5 0xaac940adc81cb475daa13f2344452951154b1e010291121b36e057baa806bc9fa0b6f1e0fac520184b97a093860392590ca98b214cdd079516a31eed09641830144524194fca11542344adb154b6d50727b563c40b68c47c20c0aa79c848d7e52036657bb705500d793f416de3c1f590430210ae3512536825ae5e86de32a60 0x5405d927ed27ba40accd2e648acdd4daf32548ce4db67428d0af59bd2097d3bf0420061fa9421876b07c61ef915489260d1a3bd929903567ed31b42ad04ddc5d8e74a47fe8c94152e907609541b104d20b429509f680db2559ad6d743ada6d2055c4790351ad95d7837af5a774bf6cb97588bfecbd7feae85d93473a92eab9a3 0xcb0eb0d9206a41ac0098726586f67de323b0056b66ae947ee90590fa446f8482542477633b95fa317a66166b57b42ef68a1b398633516d9ca42520fae8d890cad8695ba523b36ed902ce1558e90e19bac01fc073ab504410baa1027044466cc5a836841d521147219ba906945ce2b6b07c675d0f7c9dea2492a765cbbd9ac34b 0xbfa44295ce99ceca03053d0781262738210aad44937a64c00987b867d21095fe5012bedda73071b204dc114b7132d07ded1a134cecf58c55474c6a05815913add0060a5a16e83c012931b908140309250367217ad523b13daecd273ea2ee95b00ef95ba7273258684c97a166d0bbda2b3084d02d18f113b0152ba51928fdd014 0x3b240c2c97aa023af6e2030a536925e68e83dad2ea0fe01a0af58348c233bb6e3daa36d450d756425509e12314acd020ac146d4f78722b449f4b36a546c8dfe01bab64fdb495afda4b69bd01bcc309c8c448cd6e80f0060c8aba833c2861a93a211a914aa56b00719dbaa976d150896102e6aa2e267695fe57d9404c1da0a91d 0x7286be1adaebc920a4526a13f2dc55409542820d848686ea522d6d01090eb05d3bdac1610eb87af7686bada6d1db6bab51b81909c75a6f7ab55e986e3684622e2142fc91eaad33b47016e26a0806971b76e8a709659eba8220e96bfbb68eb27556869ad244e89088ed110a1173b887f25010083c08111bace2de1280686cf8bf) (l 0xbf7a426d783253ae82a4210a42bc8f6cabe1396bef6ad1200ac268c7b88f1aa020c17127c0063aeabc192bf949ca0a90843e109c3b05074492a90cdc0529c9c472916be802a45ea0fef06966b64542a0787c16d451eb88e546909bec0bf440a9900968dd04de98da8768fdb6144364fbe5ab35a7d387439d717725419686da1d 0xe03c2e7e22ba4526954b74adb0748a44130d0dbc360065eebc92bab5142186317bc629b0026049fb8020926206783c17b46506815473c35da4b5b8d40b0e743cd9138eb8d64fc1501d6db5abf40350b14935dc0eca0650e5b3caf4da8418108571a74cdac7d671f6d9d249485d0214201ac947ef6e84426c6ca24f800c929532 0x7da02276c7bbdaf0b6fc3a2475032d019e92aab422dd1f864946ca4522a94fc291540300088b64b201161375843ec6a8083b2b70032a6d44521cf67e5087014622a950eda87ce7b521faed1f612c8302a9eed0964a720c0aa37a6a9780948b6b404533f425d23b507f78f424443ae53dc951c9ae46be7a5000ac72246f76a5ba 0x43bd3ff4e3ad3503b5f542d04dd94d190d9443acb469d6cb5249d51f782348af2b9a4ba15745fd52f9e3d79761a42f6b7829d4ac17743d489f38be3edb902da8355ce8112d034d5065d51fc0cd5afd314ff49a5a8d499d0005ea5d86406c6a851a7baa3f8d66a9dc3302a125a1f2c64012a5349658409c1fc5db316eabe42c6c 0xfc93b8c1bf7a4e04ba8407aa7f12c1c4baa852afabcd96e946f70fc5fdce9c60fc5d48843238de24dac1c4ba17f486a14bcdad0957dedd9063f5e1d16870bc02133a6968ef87c12b5a06261a46246a31e720109ad0c881a3202fa3a53d08204b4abbda81296864ee1062ea96010e56062c9ecc5b7148edb5b5231234017711ca 0x481aee59760642b047687c71bd93d005d03b5f5c4700c45525c1a61ca5f064ba0a6c856162192aca25f3c680223834c7318b6bfd5a5cb768c91f894b4a2d316fb8e113f9aebbd33947f77f2038cd6476a9bc0200ad07008df18d712deb9af3a1f88402c2ea4b9864320c1059d427950e8804ba811093c23f770c227a0ba96df6 0x26b452144fa830b3305a6cf657484cd0020609dc2199f50f6574ee001099d477d2a4101a03c9a23787aa80066190ac11da1f1c6f8abfcc0a4b40c5382ac4339bc43c8bc152a63d87949fab1824e11a587860d17f646d0084ceb78285644ae8510cae58c127d80330a22c60b31ec7c3c24e95dc24104cea548202aea45d117e82 0x3ad9683129461371edb5a99d1ca1ca88da4db88b6bac3f18c5bf002358d6bf12c45a81e56ae9ccbc35cd0e0643205633453eb54b3992bfa0ba0716cd51cec0d00c1d55a5d7608759e8d5ad9edb1a91deba4f2b8de11d18a1baa89c8da1dcf059e7b10e6793427daef6fe40713e4d221834bc1f5853b31ead46fd008bfa01099d) (l 0x6572ac0c56aaa3a562a9fa55a82655282654a838c542e868a752994a552914a352894a152b08706bd00034ec558a45a8afe80fbea0cadf85a9dc065ab4afe84683d431e9b2e4e680631e8ea81950f53a6be350f51300b3f97f105fb5f40e6887235c6d58b9a0b0aa9b43e01c2a8e36ad45874736017c03f8560d3b0b5c6f4f75 0x20c49eb4acaee525c85c4aba2081119b4be1dc208e7987405068f4c01890989e05e6a062974ff3ac2e4547d5d74f81478e646ece5abfea85aa78ce934c2f4c332152331d4c863194c5559ecc45ee1186a612982a602a465fa97cb9997aa5e2976a5d29248b952e14b752d94b5530cb4530cb3530cb2554858aa46582a0657aa0 0x53019a860bc21a29fcee9588061c2e06142f605fa3c9bba6853413f92816dabcd73c2ad2b905deee43e04b245b51ad78342b5c0cc95009ff75b4b51c734ed3532740f5253711500d5cad51491d35ded05549bf1894055840411eb411014074b610835f5bcd40c0a01392e4b614800c3a6baa417edbd1cd191e74ab55006d3002 0x49807c347403073fdc489305b75c6448cea262e00bdbd00f62d4a534644c044b0c699bb96ebe3a019fc34c97d0a946551cb444185010a17b02fd437b250063643f3000dc8eb096545ebc1bdd71fcc0e66a41751916d4d34e79d4735e2d80362bd18379310ed7d1d3471d7c342593fe56e7d539352bc802ca35d12d4085848672 0x906c9c0980109fe900c1cb4d4d60d6423cab4a4ca0908d4d630d28e6e17aa46dd9a41926870f40642b1e125b9aa2a95a17a898114735a4d4d438c03a014ad401bc65fc3ada002ad2f899098bf1a09f9aba019fc34c9ed0c571b5b0541f51b1479d4939b6f6e4dda15b2ce64c6e83ca40ad912808d1dc5f5463cd80b56a3005b3 0xd1fb5c558325a2c0fc01cc93a6e0032a300d0a63be9b1ac1bce5db4f6a0c86345d4f72a4d3dadbf84d460222022bf5827e516d89a1aae3eb62a901ad37468d9a32192d3ba7fea03a38ebc9ada501db51c8ba6815898212cef2d35f46adb0d402501283433559c755faef1d09492613006575aac4c441a6aee6ba34ee7c3f0932 0x51dd7a8200d9d8b100e809404200172fd1fb9c8080018412947a2ea5df627d8934781cd61a2405d43fa862e8b2e866c9274032d9d28f45d41e05389f624d1e34d9d28c127a8cdadbd3413f4837e4aad3c4151626bad25a87ee4ed2605935c829410001f824677577db7364503d41355fd3675c47011b7486e0dba7481d1f747a 0x882a0642b160373be7569f121c1dcba38ea3ae29d905a05685c7d75fac1b5be36dbdc916440950c5d636eed776c63ddc88234ceeaee8c450b026706150332b172e80029f468457b146e7ba0dae48a093c093589e866ca5f958b8ff4c600bbf17301311ad833684a44280011b5a21a7a1d2246d4ce5018986bcead9d28f45349f) (l 0x8b46fd20b7255cd76a734d37b40472d07148626cadb2d486d99d011fe81550ad47c036df24c70261604c535245a190ac5d58e400053e8d0a8f57bd8af628d5d17a28308a4537b91e82c14546fd7c35f2d84363bdc2b484529f6f0d5d05229bd13d610d8ef400533b1c684c015d005d84ceed43bb762c8f7f3116f900de13e198 0xbe5a54edd896563f13d0e4da6f7bc6ce87e04de1600caaee858d631ddf674bb11f8eed2c9d3d00f50bdd64605b8260d0b6f58300d0fda150bc4b9dd48323e4e6223205600000d80b9f483ddcefbdc996c735d37f473d0756cbd475f36d09b31487da10b852fbec8dac4818be5d88681c5a76ecf44b36623c81a569cd13d563e4 0xb29d7214f00a588f50fdaeb614d7cbce3d9a91c98882a1e82b000044480efb60373bff4317e0eebd26b08d1d703d487d08542e3f7a09f8ca4d8e0acbc9da1fd9c827884010db731f0c841e1f3b936e2d1eb7bde1a1182ef59f2f2f9a1151dc9b6ca197a6b2e480eb11e96ea4028e3b09ed4988094bb21dbc805803de71eae91e 0x58062c63a41ad79a3aebedb0b6914b02e95ba2b75bbacc25eec606808a0014a02c0e8481b7736be4977535239860622858498543d05600004c1a118ec5da4168adccc25eee14010a062817699810a2bb77ec15a8509da721df745e82b49e215d80c5085ee4d26369e09fd0a33809082f71e0cc3bb5df3017634207d007c2645e 0xaaa6602c6fa1300e0c840c13632d09e0d500ef8c126a0748f807303d24cbf5110890483614404e1b03a02560ce08c08141c15a242d2530145e508d4be5d1090891d809135763a68b5107e60349699c08104ee48b9a2c164e5cc2619000056ea4fa89e80e809404200940a5ce74ac415a11120556f80ddff293e2221e0aa6d340 0x8d66130da3b1356811abd0e9a5e8460938cdb0a0ba98ca322ad2e1000e04cc23636d8ef4a5537eb0a54c45001723d0355e1d396f039ae79e0f02c156d2a4d41010e4309462529f1a5102c091352c74c00c1530d7a4840f5df3c164b52509305d6a0a42807d4500c08f916756e80da7546802a3ff130bc0e858498c6466e3fa09 0xf89c36a022847a1e84804a936d281ea0e127457a7807e08058970d2a0c7c930559a96a0157405e131febbe19803d2348286e208d63e31cac74cc1fe96369a81d08412726129aa16126190ac20403d02c6d9414ed91b882357411936303b350da2cc246d44a96a0420809c31e9872563ac4e8845f1275b78558f801c0daa6a008 0x742750d031929b93e836a59ebb584a408eb404d31ccca5011564224120e151013862318ad4933941c27a242db50b144301c4f46751ccb2d325403551080352c25a1d01c09bc93ace87e166631d3c0c4b323c275ba97863472e616a8643217c682c41518e805583078da85abd0aa0409d5a7dab343a2a63528e6a76e1da342ad2) (l 0x66615c609a0f288ca0e16d01940f48101636ca0a76c8dc4142ba08c9becd4369b041236a254b50210404e18f4c392b6d63b6b33186d786c211f02f881c0e686f4a16728166dd8473562879d8408aeda7e9b0d2eec3a11bc1a3c2ed4355376b26f640d049c042728db7544311c5741c51a54b4d32d405561015076842d30428ad 0xe7ba1a314db79485b20692bac8e8ce86d533951e890029431776b32372dd23f433510ce70adc6b62421509359788c5b6f87d966c0d288e81660b024080872573ac8ea8a0d6692d5a25f735d56ec5d5cf305d08c12701119886c7da122216aaa77e0b7ddabcb36e050c544329c23718d07d4ce50215e6b8da0026d966741414f9 0x944c9eb29b796c6e9105ac89955beddcaed51bab594baa3254c2de5b5ded79ab3756fa072900c10ba5c7457789694030f6d7daa1832b4181ccc372cd167c2019c0d5443c3371cda9761cd990315d545c6f8ccf22b8d4185adb7c5e03d7c56f1391be46d8f0f11d008d02256a59c685d4b0d9a7602a10b8509806755deb27a16a 0xfdc7f6c4c61626fbade90eb5a038bec8bb256848403189c20e01565d686ea11a1eb96764e17c637a975a1ea44c5212ea2adb7d5a8db693ba56191d65346740d28b0eb16025c6d25d070f6c3fb53686ca21e1bb8ee81ab424223491103aa8b9df1b823440325c8dd2d2a5d4d228c9530a07330d3ebbcb54370be1eda0db5d007c 0x141872eb911481457edf2e802fb626d9d050519892355c06ca647a0d5dbaee8d009167ca208b79ad035cd28370ed08cc55393370719d91f71bd92746539d715a1967e6f074a80b88d282872eb00150322ecdebc834a2046082dc88c5a1967e6f074a80b88d28282a064e0ebd5a965102357ff8339d4b92b0d1553323c38510f0 0xb474080e8f81302a38de34202f8b4150e8101da96517282f75286eaa9c2c4eb4b30a54fffb0f59bd010ed443c4b722d0399b6a06f8e6e35b256c91b26e909ca484650e824b920faf8fde3b17dade023424777a89440223202ccc5670d21f7850e5a585065a397db50577a88954928000e34ae44522321a43ef0a1cb4b2d1c44a 0x3a112a3da8683476eadcdb710d10e0713dc8f62c51e54155d5374404135bad5bc091dd7a0e05fec884687ae147865bdd66f6b365b4674b17e4f792d21a265270b134bfdbb96fc16b79f4dc4620ca84019dcdc958d2fbd032be475feaee49f24e04fa312ff4b5d2fb645b6adde6de31790d0160023a040703b79ae917f49202f8 0x7c80290afe5b57abcae118456c605c57527808de84c0a8190c82ecdebc9b713d0398f6d7bae37e41addef94ca4fd058fcb76e82ca0c2eafb17a8cddcbd2221245602f0989e002c4154888c5618e6b73b5de8f8ac1987b96a8e610a927a1ea8878a6e49b9068f4a0b2eabbb2120a2dd8a020b3302b0408456931360989b8d2a74) (l 0x4254d8a7419527142673cf7400571b4285bc8202f90170f1fdafb505735b594c8bde25a51ee9642001c127880531d85b14ec4fab06e77ab1e968d0b745d8c1466eedcdf42af23d1f54175bbd773101443a1c5f727df114bc04195d63485d5453f187a5ba22bdf112ccc610b6c287e210440f338380b5985ab43809f8ce9e6379 0x82abc7c00e0e25e7843a0e81e362dd2b709dd0340452734a052908ca31948b18cadd0755284b13276969e4f139010055e838a01a90e9da3ff1400a942d54a15d6a1407ca1d0054165a79c80802ab73ed009403f24c9ad2794647ee0706dd998275444201afa67029571f59545c0f750890480170cdf51f5645a0d1e16f6a07e2 0x387ff8687374b85bc8ac1109c2048aeb58005a297bb750d1181d01679ac1ca2ab04852e6e9d05056fcfe805a828501c21109486bd838f39ba090aac72199e287be0bd9fd39e0384b16fc280e6ede410104870bd02683a4ee942b86681c0c142d5bd0412991e66e9c8aa503555a5dc369f404c4a9d40ff26d9534840555416167 0x4201b9a342856a638023a02d05aa12153bd5d4a10056e807e5c21439ba20aea3a1a1601c002d04c2810543a48cb050a0060b5b0cc2cbc9da01953c4e4003f330b534140b5430519720200add00fc68385ea9bf5e85a41991ef924801302a1e834c9841aa9264ee942b0b11d71169f43c14418caedd0774bd08f0cd31ca3656d0 0x7a31ad2e7ff959a586a91a13956cb1b87681cd13459fca3656d96f4074dd01d5042308170e349ad368b5a6033343153597528806be05c2d44e6683b617ae13b7a6835ddc8315f3787562653907a8200aed2af4afd00fd2e3a29695de2359556ba16e17aa181cd0f73fd70be31d167c200f033917edc9a03280c3008c1f52894e 0x89cea10a810a025103c44b53a8d75a8bcf6e255dc82e58c86b26653d4c2b4cdd5abaff42d782ebe1a13aa7b65c784072544816b824982f6016b8b47002a1e880b71bf7e4280c9438199be7704cf3993c49da0a95ea59dc4619880bef5102ce43a94f504015fb99e807e1e0a2687b0b040064a662eb423247b14067e95fa732e6 0xf90186aae1a940e972dd96f459fcaf659d97b4044736d213a54a308cb3d08d750dc3f5640a569126833f6e3149f1998ab3b2709340a4c38b2f68380b599da596e1dab439786ab5a5d6a740562cac1a3a66e8f0d9a0e33d8d36e7d295544233a14225025464242ad3844720e1f199da6b2445467a666c65b41ac59a1ba2522a48 0x56bb41c043517a3434c81a7a2302e59bea09903301d00e1b1f886aa5a03a351090d52b6e81093ed02505cba3e8802cf424502d46be610d9765d01153a3a2d6c38b07033f4ac1a5a233af5cf03c50b59b421c3825fd2f607091d6a0147cfff3435d2d35917044532a962cd2d059db21010e4bd805a76d79e08c28b4a6557dd63d) (l 0x7103c7ab2bcb72069c1a3446bb552503f55a12befa0c3f32d7ddd2310e5111d997636dc6b4dcd5cb2d743fdcb751341f463119759509010e068ef9fc560d4d1181d02e57961aaf91c607f5a101c1af7d224357a24cd36adc474a4d2a14d44a511b701121ac553d4ff56ed10035f00e80940420bd4375d9b425a748d0314b4d09 0x8be9846b12bfa4e10e2059e2941deb141e77c95ed09949332b46e4943ebc57406fc4c37521d7970458cc007000b4b8c78fee41a70eae5975a25a886a62b635de8826730ae1e37cd3ecb2859302b51c040173a252de3aaae948e29481d4d5b515d02852313dbb76f0d4cc787a2cae00a501bd802c5d6b49c1b7ad6243881623e8 0x2173c537cb15dc4f406feb170a020a341f5e07bd97af2e08b90e800e5fee261baa2daae6f4c24c8a5c8b7263eca380802c15e341878141d2d14c152bd4c24181e59d2439284caab6c85b24ec97b7014e53d2b5b55e5dd2db08beee4761056a3c75ada40f126b5f0068bec5beeb03050b9444d085fd1e0bd67ed12fd3d628b830 0x54c0e8dc709823e4c62d8d13940cf55b49af5d007da1c57f4a0493a6ca20ba982742c055ab5357401f6870dfd139517d0c142e5085c46924c6ef7c8714ae1104982981d1a9d20a14496ce46dda2d41d4380515fd9274484b1a870a869db060dfd32b50e0dc06d19431fe235092b8fcc1b4240640a5308a362bf45f4a45c04634 0xa272e31bb0a8462292901584541a010f600fefae546753f60c94365c8b50554458aa009cf304efd53050941857f5aafdad18d0e94803b1b6baf4b96d60f1703dc70981cc1d1be93650b18dd85545ab82c143d501028ab6c93a311f3405326493615a8e02003050f9421709120a0e95eb0a0b2220a986384c0e60e8de7d0949ac 0x9f4921d940707dc21724d397572cbed13d4475d9b666d99f4c3d08cb7dedd66da5a6c2c71849cd5a32a2a12608ae2807584334b03045095005875545ed6a9b8c42a178236553068f71c5005dd213a13ab6906d4029869da23741814d1ad54de6a08cb32ec2c718d57dbae988dbdc1a3181499b723dcdb498449cd3a726ae597b 0x94bc0498341d441530830a9b8159400d17d3e70d06bbea22c012503cac5354dda018905c55a36521bb4c13a16014d4395050ea18fe8de8c735e814cdf7a6125e47b850faf625638082c977c054c06b683058a02b12926028013e9b217c59fd491358ec000c6bfd983b9bea55947d3092f23d2615d59f5e33bb12ad2fd9629289 0x840007e580005b0883e16d565d6b5303634b0fece42380801154a00a6a9ba3da252e43ab1899f8fea53602230c0b8d718b1ef4c24cb7d0290b2fcd08e6ad9b7769d315fecc4dceb727d3a3572cc1d1495a7d56f538714bea1978ea18fe8eefa8c0daa900f170edc7bb46979a5d697bab38e68a6882a618e1303983b34b1435b0)))
open T8 in private def ad1 : T8 := (n
(n (l 0x6b413acb52dab6c65a8284b6ae09ec16fd44b4bf5956806352b9447b44cdceb448511943e5dd755c2dac222dae8e480293b8e1303983bf5a0441f35a981b6a75c847010041316eab2ef428534a9b940be75e2dc634375d9f768d4efbd4468c63603d180b6f41428021288ab25dad8d570846c9977a6411f2342c5c3fb470f57 0xaa6f1dea47b7004a6bba2219f050b827b0b8b573d3af73bd45b4bf5976a1c1b94032df450d33bf21d60cfaf6a5cff77ad0e96eac9a183a5a0c0d13144359034672bd18c00710944a5de74872cd3b74c4d5cb31b4575915958894b775f44977404f41ad7aecac6dbfbeb7328e5416e68297accd3ee802139dbdbe91329fd2e798 0xd59319018488c180485891b7c284b2a1c000170ebdf6395c5b096460995c84412cd425dc5de0417c1f8160a1eab07775dbd561bd2cf40bdd6adb6104cb66a208b33770a13a020be0fc0b050f5583bbbec309768dbe7cb310d6b40502bd7e1287e33e2ec9265177ee82799dacef7b850bd50e0dca5ffb70e07453cd3568df7049 0x833e774bdda9cc9dfd0956b7a870931c1514d175470305a7af050b827b0b8f574d1ccbf597e8dea01971baee896b29289abbd6af2b3046c8990000b8b2a8105eb5e7429e57aa9b81448f571d5cf559d2df4434f5040458aa60108bb536573483e550915695c22bbd60b00143091a6c46023120a442735db1326d19828c0d681 0xe46a7f4b999be35a471d57918bcd7f4cc233a383294cda5f198024196cdf51b7d8b62e71894585191d145e5d874bff24c87baccad10144852d1b4eed9b2ba8a4a003e65a1a0505dff4ccd18c5d529c114003abc5a1d05830da23acaca28aefda5d20f9662be9a0225402212bbfb3fa5cc505df743466bba02fa2dec1f116d1c1 0x758968dbb73eb900c09cbbf578f587d11eccdf18d5537eb1915a952158821f88414227ad77ea3933c3b91a16dfd9ec8ee15afe998060bb246f5a95ced104ef94fc42020166036573484452ad919df28f0ec39b8d6f0af7eab999be32337d46dc2c184471119a88541a4d1f5e1db7b43e0958b078d5f4d01ecb2dec393088af0e 0x68f0a3328b4a7728cecba93c2b422b40237085e9a8750933282caec9bd3024450463181680235ac10e4264a4e9b4ced14cd7590030c98d6a3306dd87461f46458e020008460af3299c03ab20d1094f4ba76c9d299706074eab780be0804020ea640be0c758960c11b7e65394b20d09d755cf45f174ed93ac3e8745b997c04e8c 0x5d330310045b540c5d571877a8f2a64e8c6bb36ee1a2d29263242a2318c4b9bef4b4aa413c2517961bd3653089025a008ee98488c181e291cd25904885e56916ba14409c287d60525a19ca477470484190510647aeb8a1630afd031715c4f1796eac640e00f9451697cef766d8b9c5e4d46e7c04ca1d4165493e9822318c2b9b) (l 0x90eaa3e322e9bb1739d418021659830c972964f0cedebb0b27bd9eb467511960a4d4a0f3ddd9f45b5c71493212918c635ce35537eb0159f1209442558de32bd5a1cda861f99a0f955e7a1ba8616feb0458c1271e81630623888c715b554569680a89ab7f30402a0a2699a1bab8f5822c637085e18bd1c0bcb2be98dcfd00c8f6 0x2481d61a06e605046f9d9ff67ed0094dc41d04b4670541846b53ecb1cd03d2c02a1a86885d3da2a0ce4b1a028e3c1480eb5aa3846105465ba883f3339706a8624024a8179a72eb2afc8ededa33a80df656e22f2a0e3ea36a8c88950019f743a5edb4069b2882e30855ac718523e243b64206058a470543164870184c70d628f8 0x4a135105930c23eca23c7b4142c003d386b0a7a8ac844f25617958a2b2fadf8467c9b78413e7b4cd0000490341d330050c8f18149210ba7f6a0d2ce92782902dc991c230997ec46883f3419716a8624006f8d5cb181498437a80de12ae062108dcaa9bf594e7ba6bef759aba49a4a8a3af906e42a318d0b39edbbb66c0806a97 0xd998ebf7a37aefda1d33ad2a1aaed07b43e8c6ba06d9580ca18f8f0c474a406f09691c9738ddbf6649360b33d44572cdad1ad44079c6b5108d1c0400b8b050d8d1a54cd5f0118416fac801e80a0969205f5b3d61da276c1bb38d164338983dae663e144cbb3368daa256362804df01a1dad07d12918c271234eb84121ed37107 0x3a2aa6fd669294d8812ae4060559766ad1d14d15c98c808468e0200180e0a2fa88c1436f46c5341407520128dbf5ad6216945c5c8d506d5c3a384d6a30990ea860178a83392ee89003ed9e44372e0c836a0fa9a71001519b6835f2485e4b005b5ff97235183bc04b7f49f682e90cdedb5c29c83d48e005ac8740723d363402f1 0xc866b85076806630805a85041223c97602c735050421d1ea5f50b222ebb7e0c4a20005b3300537dd323d2014408cfad33ecb3fff27da2f73ed58c02fd67687deeb3734675091124d82c31f0119d13572f3cd1d94d35475cc52aca389dcf6e46337b4e1d1bd40a51e18a6988eaa4c2811157013a1e926c16b966ee8dcb9deee5a 0x13b9d6bfdbeeb0758c0ad1a74a05f8c8bee73d45c3909dc98d1a8e1184c974dcd50c02f376e234186704810dccf25c1930675a85ea13a2f206bf718804685806ed8a81cf73028b6f7b7dea0e04681ff89e41da4807ff80b73020499aebffb3ea8834604282802fa8c8b93aa13ab7f10cce41ea016ae1592e984210e86ed8a8dc 0x2d34a0a5f63584b8b0e0a3e32e726e513ddd2359674b3da05ac729ac49d12bd669352f0443f28d11a9d2c9dcf453a482685899a719a01a46dd83d63787d36f46a57574137ceb53cd17168e605b2ce9b9ae36e8ba43b706a05a9768863803cc2fa81411d4f587681bb38d1644c10a19751cd783dae01a1dad0ed21b93033c8802) (l 0xb3e3f4b2125a36e05250d88e80d1205210e5d5b38e8bea5401dedce71d4e8222c729ac4242f05d30f1423aa1ccf74e4d17d406915f60a551f1c99c0db604a27fa2c28c8cc3eb07683eeafb2be910c8d38a28fad9a688887e37ef4dd42b653de3f51b71ad424462e7cef7865d6f642d1b55d8d7275e868fba4690ec49e95a3207 0x592614c6bca570f5a5093eda3133dd17d59660bb2e69bfa09df1ba18fca764f107da45008bea98110d1114482d3a05a9e2ba667bb700e4d0c3c9657823c567ba2faa7dabc1b9f1ad4273044ca63213a0a540326263ac810e16041f4d95782db19ee8beacb305d9734dfd0c7d105ea2c728fad9a68896ce21f8dfb42b653d6136 0x8ebcb3af4093d436b3e57473577b524135a1105871d66368f6b3e53472577745438ca6a217931b45b93318f6bfeac48dc178b18368048741ba0f90c7da4af5966a45fb319946696c2b3e474315ebabf3aeeeef3aa9e0dbbbaec4731339a1337bbc8126a10e4aec3fb5e4d3ed17d7be438a570b4ee268733dd98f7730c3c6b509 0x40ce5e7aa1a0cb01e861e38a80889980dd07ca180c7dc9ae92887da568119ecbe9c851f56633287520a334b600c353de99beea36f1194458c85e1b8442daa854504a2b42f168100a8a6f82a385932395a06a20150242e5579ea0cb01e861e122365654067a66c7b7d6b73e693db518de1de1f5fdd0c50eea5244369bba76828a 0xa93a6fa84a1db2ce867a7ea23b2deba3a49ea5ab20b280682c5ef3649b2adafaa3fdd1f4ea3343834de5397474577f5e2de474ce088fcab9804348319987875fdd1dd67324bdfb518d43f757da216146f0ab218105deda68060117fa169a0e6d6a622b8581e983282430aad02014efd2f089ef82a385932395a06a2024d3c5a2 0x8029eff4af6fa22f4d76ed8a79efb308f90ecf7a497a8ea27b2eeb2ffa5a793744409a8eab898905cf4254bd44365bd0cc631c54ddd06149bf2114e1519acf99d24f54d1dd5e2d6998da6d0e972f36812a0521842cc97693df294fa5ef7741abca2a00517dda99318277caef31a3aabc1a04fe968076c3cba998c637a9b7bb1e 0xbec69066da0b81f70ad31843aa91a318fea333daa23bb76b17a23ba6838a35a880cda088630f342f50cd349b56c0db84e88e71a31af45a033d2e72a120d2801a87e8c482a59805c26d0262780020cc705bb9ef37a318fabb66b13b9bee70a02120d28d4bf03061f23ea29a0281289001330cd1e5dd2b781dc9346252098622b 0x141ddc1a482347853cc2ff4b886ecd5b11b381091e6be10dd43b5acd3393a684c5cec622f5208113b947e19b4ee28c20ab45db20c19f5ed9b046e17a32291a8cb5140896c6639f4cde347855a5c1474ba22e2fedfac66e75a5a38ede4767c50c3c655e93788dddf785dddb4885527463201464873b507563c4c612a6068be210) (l 0x8c815211ed4f3290795314d3a309036c0fa85ea11a86e8c48024dbbf024b067290ea44a9a5b7eace04242fa6f157c10085c359a6730ed9d340433dd7512d1092e3cbe1acd33808d8fcbdca8bd45c5416c608560687e210232971e046f38d02fbe1e17168bb17aa40a0b3f005f232bb95f0b054ec63e0e0689f39ed52b62f70ad 0xb879a23bc66ef7bb9eb21bc96f2ba462a9ba31908a73d979fad45a2e370da7b46765d4108544744470dea74a4b9034680ab317d2655dab3bd0948051393d53346320d4c73e5a734234b9c5eef5a799c840ac2aefd62db297a60b2096a8018c089506a21a1ea914aa5e8c64128b8dbb69cd31290795a025cb15d2cce828294ad1 0x433e4b518d09171b96d49b0b2a0d2014a78eddf754775d64b52741508d5a00d9aa768c642aa0a4842ab9f2e6da6e8342238ee4d16b97023776acf34054a0a0ced48402137c1bed40002a0ced7263a525c8823405598c6932b3cd11480c2aefd631a599d02ed5000883f2a25a89c5ce51073a774235a5da74610140a76403f54 0xcba08d5756f3d132a4540d29046e28fb47058f91e2bbd2e9d9f6ae8cd3aab08768dba0d07051ad53e1d0df9d2691caa7e8c64328a0e61223f3d48a97560684ca37147db1f1c94632ef45da30888eae9c4ca4b9043e7da88e9845d19a75f1321da36e8e0a35aefc23954fd18c86564dce80a0fc4243f659b6d9f7bd8b9cb3c6b4 0x2a90ac410fc4202f51a44c541db07e8b6e3af41da9af1a48d8e22b468bb488e9efb173aebcd3a2d591c18444f515d1705eabe897a25d27c807400d6b0bdc4358bd33ee72ddd377af81de1f598fe75221a8d68666aa8042d036af59bd6ef21bbfeeefaca6f2dbcce916ba16e81aa184920aa8e8c6442acb0e86a12adf44474d45 0x6cfa33a2e027b95f4c2457e9f2e3b4062e7c1d2ecc9f211d63db83e99c5eb24949940112e2befcea0cc244743d50c87465e4f782de6f493555346322d5c5e42857016eda2aa45746e1841905da44f4023402154915b0cce125f25bc0ef35ba2aa8632492aa7a31914ad2e2124828043388de8e7c8ef01ad231912bbc6b2bac2e 0x40112e1b3fc66fc6cd1a4f91a36411562ae96814432b8ab24134e913d008d008652496c333842a9fffc06a31a2e257d30911f788925f8b8020a845b45c521ae022a558bb506eefbc86f03a42ab31eb4356d86963db856f10bbf42a2146c8655614f675d7ae046eb54d4402a2c7b71dd59bad64e8ac674796c1f4925bb50044b8 0x7e44f57b022fb46c1cf51ed2ed0441ccfa51b11940a119d331c16b8bf4d6c7eb21adc6c7010d3d410153008440af61acbef55a7deef7acc6975928aaae8c6462bcc092aa79280852abbb378069ab6aac02917897163da1baf97b0adf95963049fe4e156c8652556e046eb54d4402a2c7b71ddf91be3e5dbb19d20db07d2496ed) (l 0x9fda47ac88b4be6ef9992e6be175a88360b5bc9cf6c4a05eb2deb7a23a06b015100a42ae90ab9300a88160ced48423a5cb87a548983c107c5da4c0112262e780b289cf69e615a9ffee41ea6afa61346d4ccfdd239616559a8e6a5cb2001791a999ddf759ad2214cc0088f09af8a171bd6d51bb7ef2dbc2ec884612152904a203 0x1a3c339d4b9c96fcec68d850ebd77005c06667285d39011922d4849a53dd4a799de236a6842e54c38805a892ee46f6d3491deb1b116ebba033960d749130520887580bbbd18c8e042ac788bd601d2379d50b2abd00be0c5e1751dd48b42761d171be6d5da11d55bcc6f0facded0efface6cc914a32224216abd45ab80b4cd6cc 0x305a3cd21db2189ec5cebc34c6ee11946921bd8877a3da6b04efb9def35ebd24f8bd4b8cc380934a0139bde2b55f708b7f74cc567ddeab9a31926ae2fbffbcc6f13b7362fd684860b31b7db586df01d96a288b7e8ee1b51edfa18475482d7b484520d486506bd27726d5df84748f6aedc4caf9f875e20d9a351c1ea201a48aec 0x7055497a2510042715c058c6d13acc6cffa76ef03bbd7c76f29bceef4ba5d64eaabda3192ab59f7bbc66e4bffa32138383a5d9893423a7ff710d338bd64da804e7378bd577463251705fed1101b90c15a664049c54b069219dc5b4945c46d0c47406d51b3eea41bbfee3da411562e6c12dae7dae680a888e0ced484f31caa490 0x98fdb1ead0b8090680928b8dd49745c088c90f41bc7ef51a502ac3a31930bc3016d6663e06ec86abb06c6e9100a892d524d196a02dc4f4ce13ca0112e403b59f7fa322e0945c66a49a122253a98093eab068c64bae8ec868a5ea98c17d70f6b3efb45c73dbc6ee8d40113490e6928b8bd48f404272484335be85ead0131a60a3 0xe35c7680abea649b6aedd177e9e8d9f4b23292e24dace6d4c98cbaca15a6b027da2d4874faf8e927c8ef1fae2faa3db5698c0bb59f83a18fea88a25da34ff50104ee03d3918e562d18fbfd2657c2de16937a1de437a43655dd81a378558482971407af8ac5f56309049d61e958ab2c2104241243aaba680322c309a09247a7ff 0xf0a04001afd199072a4c24d37087aca0a661a6e2289408320889018e8b439526dfdc110dc26828419c5ed71a4b2a25a390fed04fca552d54cd5aba8e7c4eaaba0adda870c63279467446288870ac800c20ce2b4e452914b450e140864db1122cd437511d2efc6c29e352f5b802a0cb42e08168135205d4f41d33946efd5c633 0xead73d0eb5f87aafacb946b5da7def2fa9a6ed1a5ea935e51a1263a29143acf55633728d3ef6da20c7ab573c696a68bd20b173cbeb64181224da1bb497b4688cfe518301dbdc01466f5c06061d11d7ec55afd015ab49a102be06f33a8268e43fb756d44b7b5d427439539d414e4fb8253e62cc83521d48151c9730d280d56056) (l 0x662e956e8668de6b7bbad2936b03680f49a4e03c505141d29a5e28888c94de5b6b5747aea523b2dc6372adb2b56cd21569fd0d9f13c0d00d2615eaf9bd41b799d3f7506048a4e0253a96ea66ad6543b5213996c9d51978cd4bf532d19d14ca5b299ab58555b415bb50e191aa3193ea321cacf48c1542463a70b42c56d00a73c9 0x41b9050bd80940b9433ee0917384806b16adfa253a0ae172f53ab168dc828468af04f603e2a80892f4df786dcf916a1c9229bbb6cd5b17eafcc6b2ffc625d0283d60c052adb7f98e5bb5cbdb748f5475d932737b65e2b413bef77c0d268876937fe2eeb8a87e9c826f05ec1bbdd6d67dfe93ab0468887cba02fa5b283c531d01 0x87ed4ba11814e2f539d396dffb65afb49bf4bb790de376bddaef485508f7a03288a762fdcbb4a67a46ab76271f42c4051eaf9e4bc6afc2e9687d58fb2dd6cf683de73443a47539d459542463acc16d069e9e81d6bf279dcb75b3de735063d598b7bb8190296fde7b44bb40f509d2e9626d5bf67a207b17e8005bf491412dfef0 0x5d496dff6fdee149d5c4c2491582b484405040b5048429c61b04e8cb20030830ba56f001b5aa8220c8a1a381d5d10c0475c8ad83141f03a05fc43f721dafb47365072dbfc5fada6b008bf4c506174a3116ee39782861c7a7a3ebb802680004df44a7d7c6da271c3ecd07a13d17a55a6adfaa115378bb62fd8b37a05fc43b7b74 0xcb7c2c037007f16a3cfacd6894a7f62fd793571d5a865048425fa484cbea3583b5cb47049d2a2762e724e4a10abb90fe7a7aba2259a943c721ebd5e9fa96a1485794f48896eb5352a0cdfb194e403382cae844d7c5ceb26c26bc746aa87da236a5dc0f7cd471c9ed98b0eb40be2355371c922dbbc6cd9a5ffc63b166a77bd028 0xa612e06816ae3aa9be5fb526f3da831eafa0d41750bd2f17d2304a44f01494f6a3deeb734529e913d49a1880d202859282d88f34529e913d49a2a151e9482a00daacb41c76e7d71d133e9c60000010b2e3aa9bf9fb17ead41213d1743efacdea0bab50101d2b06eadbbf129c6f7a00139d36d1386e76a0d8bf7ece127d71d015 0xfb5bb5573a5e3b2cd1f9bba4b2ead1b81effa01b948374e7bb55cf4b05a6377cd2876b9d54c435415fd5d9c74a057434704cbeb31b71a27d418008499056a282aa230e4510c88d58b848a5f839c55b15ee358c811a9567f2e354c6522a63a83d5e956b48ed25b616d1fb1349eebeb05e9480882aa2521741c6bee2c6ebdbe982 0xca9522ee7cd1c1006a0e8c08fd5720006aeb4a3db3133a3994a441c94c3ec59f4a3570b41cfe0751c7077afe373e0160213316a9b944ae3696ab820dca5206caebeec6a09ba41bbf6d60a6b575def5673de4b7c6d29160fd492119a2b5c611d928b36f01a01a0b31bb1ba3ad423f802b2ec2bb0b6805dfc22595e5d6a0d38346) (l 0x1da2c0b25141450a655f98d69295731ecaa23ac0a0af08eacb8fbc106e448a0c94a95763610d5f98d695731a8ec8af38c274f4dfb290b8b2d6c2827e356acdc52a57ec7dbca0e8f8a71f31874e5182c000d8e0d3ed1411b8bdf2fb1f319dd2b15d3d66b7aa454aa31a61dab5b803f911cf1b476a8b781958acee88f689755103 0xb8a0892adbfa4eae96ad2078ea5fb98a97a4755351c1439abaaead1fcbf817a80682bf67a5629c7cfe91aa2e596b40422b503a34cb11836e897449a4d7637dccf54594271a9ee966a01174d415c2e5c5e8084afcc6b4ab98f665319e74e7b2dacfc9d84b5878ede7b4ab51111d6262e540460dba499060a0c1616219461b18e8 0x239d441170102ea9185fc6eb3cd5940200656cade80c85d10e7f01940dc5a91a2e692d7a0c00440287a3042195508e763ad9c35a55f02231c039b711ab5ead5af9771a8051b698210c9e8473b1d6b289a86dab2b1c039b5861f28a0e6b4bb73f316252824e317a0ae03328eb94ea130bef7ba56af21bd06f67bda690cf7b0a6 0x5151ed065b298ca111796818d5a08972a0954bce802c7f408e751045c2e74d8f02973cfbba931c3be219de89102439c26ae9a87769c2ea8fe005a30bf89d6d65ad16d5a5719941c89005cea20ca7422168a320020e709afc0e80ca06e2d400c43010317a75b616804049eb0dd4fb2d2d54622edbddef7db3282be06b9df1bbd 0x456afb9a925223e26283ccea27a5268fa51a3295e88954a22125da88a27a128c680a2aa027baaaeaa169f8aa06d11b486d23bd4eb7c4db5874bc3599a0100652d57ef6976cf95acfccdb656009c749345b292e81378692d414898a8ab5df69c475b1dec79b0c695caca3b5d503546de77785de8f685077e3340615d79da544b5 0x800024ad2e241b3d89f4fdefc1bee7c3b416fdfc087c747d1744c01c9eb00a3a2f3ca0a9909e8098a00169762743c02596aa51846946814b577a5d49049c31f88b4269dd4f74c49bf39149c458401559416400c02865e7b12f9e06ea1e023f2b45755159000902a2294a537a73f2a20faf4a8a803aade6c5c8cd499b0db53009 0x369fda0da5c40351654b65f836032c564cd2b947619a9c3897478090b67763da0ca0082a4dd1d858291c9c352913e80be82c15eedaef40a0c47d1f9b7e5c01b9dfdf9318be7732a0fc780bf206c6b74fb69e3ddb5de814188052bbd0c184c7fc5a934fa134719a552fe1c0f7819f126c4ba3c035b36960062778cd5d1126bc67 0xd68831b8e8a83a26008e8c024f50445e58735a5ff56fd3b9e7e8c2eb81fbf36a90f337cfd0f1e768a4ea5eda7ba9844895297bf9f383a1728b954c01d0128bacc65101dd696ea48e6e7db9c813ea50243430fa093f5ba3115ed50379ed0c7fc5d55b446a0d16d4045597971120112f252768e65828ec2b148e53e0cd4e1a94eb) (l 0xa8342096e8f0165aa65fc11e8d024fe36aafa1314e90eca2aa681a998dd15dde38a3626d000524df8f0040db6a5bb7f0c51d71cd51db891fca7003d76d43af2d302a22daa92be9ec53b126c51a020114bd1e0f56ecdb596b6da1139252cadec99d77e068f8e50d517473543476166bd4e91ca7c19a9c3528b1e03b15696ea05a 0x2050804cf6300dd3696104dc10552862031222302d0c884c0cc812a09ed8da1de818020281d6239a90e8800f097681eaa50a4245f5019179990216056433175405345c71368a48b347818cacd5bdb1d1507d1bd1233da99306db281270d6e2ada718027c76baaaeaa5a03506f5fa19d45b1302b20328bab62227d8a742204dca 0x4002b0785daa9457b40020cd1b632dc2f596db2b595debf484230b1c31f81a124d167f0f6a4d0f26fe46e4a46352fd409fb103142665c5f2f5404075706babbd9eaada79818495b540c31caeaed4c01d0129d309101f66b4813e02462198961717d92d393017f2da91118564685325b1f40020c08edfd889010418eaebbfa03a 0x2a2d1917c3dedf4050773ddd5cd095c5446a4049b759dd59d290118d526e0482d7016a58d020c82224a5106465b85ed06060142debe668908bf65a56690f68144d538ba2ddb44211427b02efddaca6acc5283c0bb5db75345b1f7c1d418f571120209c2cb1a090aac721 0 0 0 0))
z
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_0 : checkRange allData 818 0 (BR.at allData 0 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_1 : checkRange allData 72 818 (BR.at allData 25 981) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_2 : checkRange allData 62 890 (BR.at allData 67 27) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_3 : checkRange allData 116 952 (BR.at allData 110 139) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_4 : checkRange allData 85 1068 (BR.at allData 148 388) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_5 : checkRange allData 79 1153 (BR.at allData 187 406) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_6 : checkRange allData 88 1232 (BR.at allData 232 125) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_7 : checkRange allData 98 1320 (BR.at allData 269 369) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_8 : checkRange allData 86 1418 (BR.at allData 307 609) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_9 : checkRange allData 102 1504 (BR.at allData 345 956) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_10 : checkRange allData 98 1606 (BR.at allData 382 856) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_11 : checkRange allData 94 1704 (BR.at allData 420 597) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_12 : checkRange allData 133 1798 (BR.at allData 459 154) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_13 : checkRange allData 74 1931 (BR.at allData 497 599) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_14 : checkRange allData 70 2005 (BR.at allData 537 373) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 818 0 0 0 h check_0
  have h := step 72 818 25 981 h check_1
  have h := step 62 890 67 27 h check_2
  have h := step 116 952 110 139 h check_3
  have h := step 85 1068 148 388 h check_4
  have h := step 79 1153 187 406 h check_5
  have h := step 88 1232 232 125 h check_6
  have h := step 98 1320 269 369 h check_7
  have h := step 86 1418 307 609 h check_8
  have h := step 102 1504 345 956 h check_9
  have h := step 98 1606 382 856 h check_10
  have h := step 94 1704 420 597 h check_11
  have h := step 133 1798 459 154 h check_12
  have h := step 74 1931 497 599 h check_13
  have h := step 70 2005 537 373 h check_14
  have hlast := h 2074 (by omega)
  have hzero : multiLits.get 9 2074 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107H3R1H4R1H3

open OMA.E107H3R1H4R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H3]
  intro g hp hno5 _ hno6 hcent hsplit
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g :=
    ⟨hcent.1, hcent.2.1, hcent.2.2.1, hcent.2.2.2.1, hcent.2.2.2.2, hsplit.1, hsplit.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

