import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R1

/-!
Erdős 107, case H4 with g 6 7 8 true and g 7 8 9 false.
Credit: @manolosake for the new branch certificate and replay.
This adapts the certified verifier and chain lemmas from the merged neighboring
proof Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R2.H1,
originally from commit 7414cd75797ba9e3ded0e6921083ce214e8ca907.
The split variables are g 3 4 5 and g 7 9 10.

The SAT encoding uses one variable per increasing triple, the no-alternation
condition on every packet, and clauses forbidding monotone chains of lengths
five and six and the two prescribed pairs of chains. The fixed values
are propagated before the individual checks. The new CaDiCaL refutation is
trimmed backwards from the empty clause. Each retained implication is
replayed below by kernel reduction, without trusting the search procedure.
-/

namespace OMA.E107H3R1H3R1H4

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
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = false ∧ g 6 8 9 = false ∧ g 4 5 6 = false ∧ g 3 4 5 = false ∧ g 7 9 10 = false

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
(n (l 0x5b7bc0126ac01b37bc0126ce9799eb4236def8ed92681236ad0049aac01236f67ebb341236ac4e55d219eadbc56dea2467cdef96da2681236ae009b7be3a6589a7eaf781236de048daac1236ef85d88d55b6a8981d848c67bcde19ef7be17624581d84963a6489 0x97d9f7801236b8ed95e8236cde0049abe9facde048daf59facde971a26a2a65890049aba2a6347571ea262b658a571aa240236df0049b340126de048dabc06bdef048db399eacbd009b3795c6a8b571ea2c01236ea7aaf340126bc048db346abdef67eb7386abcde 0x48db2afbcde8ed92295c7b8986988d401236d81d84d4016cde9bf9f363b659a4eda9613b694897dab780126be048daf95c6b898a8d15c16cdef975a2725e67cd8ed96286bcdef56da9e46acdef0049b7c01236a4eda9225c689b0049ab54a57894a55ce00126ef 0x49b3d2937484eda9253a574952d5e6813adef01ab7bd5c6a798b195ee5e6bcd8ed92261b627a01ab37a3c649b8f1962a6feacd575ea314b5a892af37bc016bde9799ef63c657b571e62d5d7a899719eae5f6cde97d9ef8123ade9759eb00126bd97daf795d6c89 0x9beb3781236cf52d5e2a6ebacd8b195e929574881d84900abcde004eb355d7a8b869891e5c679b979aaf62a6389008daf15d6b89979ab355d7b899bfaf36afdbce9bb6af21a62574ada9619eabcd01aaf365d689b4f1ad225e68cdabfaf355d798b829848e5d67bc 0x4144c926fe7bd8a8d2246abcef8f19268016acd871895c016bef975a2f23d657b575f2252a57398f192263d658c005ab793c794b9bb2af66fdace9bea77aafcbde82848da1c627a008dafd1957240049afc06bcde97d9f3a0761458ad96695d798c82984966eabcd 0x8f1966d4c579a8f19668123abc575aa240acdef4eda5613c6a4b4a8de261a6237005af366fbade09b37bd2937454ede924026acd81d88d62c659a8ad95ea5f67ae67f3af52c674b829849e6ea9bd86d88d53d794c52d5e253d7a4946495223c648b575f22e2a6489 0x9bf2f795c6b7a4f5b1622b64574f1a961afbecd8f99f355d7b8c8ad8d5c036ade52daa262a63579beaf78123acd86989159fbcde06b37be5d67ab4a4d5223d657c6bef7392957344248c5067bcef4f1a9222c658b8f1962e3c657a4b1e9262b648a8f99eb65e68bd) (l 0x4f1a5215c7b8a82d849d3c6b588ad9225afcebd9799eae2b639a63aaf3401acde0dab3792837458f595e83acdef0db37bc16bdef86d895e3d658b8fd9f7a0b61238f995f54c578b4148c512b79484b1a9626ea9cd005aaf19fdebc9ba9ef59fcdbe975aaf25e67ac 0x97d9eb65f6ace009af366ed7bc8f5922c016cef8b595f23d659b8ad91ea3e67bd4649d212b7a498ad8de93a5849575aa322d658b004eb780abdef048eaf436adef8f19eae5e679d9759e7001abcd571a9ec01adef4f5ad623d649b8f59ef14c578a579f235afbcde 0x8ee92253b6a57575a9e66da7bc535ea326fc8de63a6b362c658a8b18de93c6b494f1a9263b647a4f1e9254c589b5766a312c794b8f596293b79484ada5621a325704eb378026abc4b1ad612d7a4967ebaf20a213686e88d8016abd06af7bd9fbdce971a2ac01cdef 0x575b1e65f67ab05ab3792b6a5787589ea1c6237006f7bd3d6b4886d88dc1257ab86d89166fdbce9bb1ef62c648b02f37be2b63478ed96263c648a4f1ed213b7a4863efb362b649a048eb38012ade0daaf34369bde00495e801259a01aaf78369bcd048eb7d3c694b 0x52dea265f67ac05ab7bd7eab9d5316a2d5c6a9b06f37bd8f9ade009b3be1b624757a76326fb7de8ad96252a57499bef37a6fb8de579ea34036bcd831848e3f6cde8b18e6a2e657d4ed5d262d658c63ebb362d658a8f2922c013aef86cc9ea3ea67d86989265d689a 0x82d84de3d64899badf362c63575315e253c7b498f9a2f63c65ab4ada5212c694806af3795c6b79004aaf19fbecd08eb3783abcde0daaf7a0a31260048eb823adef4a95d212a57899b6a6f15d7abc9bf5f393b5a4982984dc036acd9be9f7813cdef575ade65d679b 0xda73794c795b4b5e530123bde09ab7be3ca5799bea37a3d67ac00eb7be6fa7ce4f5ad5e6fcadea7eaf395d6a8b05aaf35afdebc4ad5ce42acdef83188d63c647a8f59269091324048dead193428575ee723f6bde8b591662c659b575b1ee0c61274b1ad21193724 0x579b6253a57484f5a961091245464d4922d648b8b591ed5d6b7a8b595ee5f67bd4648d215e7d8c575b22e2c64574b5b1603bcdef4b1a95e3c647b4acde695e9a8d82d84953b574a575f2292b384a8eda26a3e67ab8b1a2ae3c68ab8b192254c579b8f596699faebd) (l 0x4ed61292a38498f592312b6a489bfa334016ace52da56013bcde006f378123aef004af78026ade04eaf7801239a8f69ef0012abd4a8d5252d674b4f1e92c367def4a91624167def575aaf19fabde97daaf801abde00daaf026acde575aa6d7dac9b048d6693d6c57 0x5f6ae70016aef5fefb357eac9d4ade8e57ead9b8a98d261ca2364ed9d218facde97da37a3d68bc872c8d93c6a594b5e8e62d659b63af6693c5b4904ef7bd8fabde4b5ad614c5b89575ee292b3789004daf20b62379799ef13c6b574b1e5212c57398f995ee2e637b 0x82c84d8269bde8b19e6c012acd8fdab7802adef8b196ac2abdef8ae95e60ca12600ab37a3da5798ee95e63da57b4f1652d2a37484a8dd266fe7bc0eaf7be3da68b8f699ed8d9abc975a2ae3d65ab4eda9e53b6a59048f7be6fd7be5726a2e3c679b05aaf79afcdbe 0x86d8d5c036bde5356e723d65bc8b58e6e2e658d575ae326fc7de4f5e9210935128f995f18fbcde4649d155e9c8d4f1e9218ebcad636f26816bcde9bfa2f53c69584f1e5223f67be52d62691a28494f19d2d7e9bcd579eaf436acef048eaf8013abd08eaf78012ace 0x8f59e713c6a5b008eb361a63575fef3794c798b579aaf65f6abc04ab378236acf009ab7d2c6b57636ae726ea7cd049ab794d578b4b15cee5e6abc63ab2760c6137048def1193725464d4a14d579b87189163d647c82c48d81257bc87189ed5e6b7d4b55ce5091523 0x4ef780123ab8f699f23ea69d0d9f3792b3748008eb7a2d65ab004b7bd2d6c574ada9640125ac82988dd7f9bde0d5eb341237bd67eb6f93d7b499baa6f0167bcd0da77bd3c6b599bea7395d79bc048deb57fbdce4ede9623e65ad8b2915d3d794b571ea6e2a6457 0x83184954e7b9d004af352c5b485316e294d578a8b18e6d2b5749575f2695d7c9b5766af21a62394a961263e658b8f9a2b53c7b598b9a2f52c379a8b1a26c1257be979a2698eadbc004eaf15e9abd4acd9213cab488f29a6e1c327a4b5a52023bcde4ace921183725 0x8fb59f23ca4894f5b1660c1236575aa712b67489799e725f6acd09af7be5f67cd5fab6717ecdab5ff7af18dac9b87589ed3d69489bf63391937288f59228026bef009af79091234871891e1b657a5366a322d647c8f591ed3d7b488b5926c2489ab8b18d1e5f6bce) (l 0x19f37a3e6abd8b59ef002bdef08daafc012abf8b595ea2d637a004ab7e2ca5798b192291a2748004dab25e69cd5bab2f65f69de8f59eae2ba4578f9ab363d6abc63eb73a6ec8bd0d9ef363da48b5b6ae70169bcd63ab2f57fdeab576ae257fcebd63a6af52d794b 0x4f5e5225f67bc4b571220cb12696de2692c5a494649ce109251346494d1293758424d0495e6c8d979a2b53c7b4a571ee695e7b8d8f196251a38294ed5e693c5749531ea262e648a868c9657e9cbd63a72f4013cef0daf37836abcf8a8d6252b3a584ada9262e67ad 0x1a737be5d69bc04dab3a1ba259531ea2c016adf009ab3c026aef935a26d4c5a894eda51e2ca3694f56d212c7b49575a9f21d6247575adf14d579a8758e693c7b584acd5294d578c82d855d4e7d9c5faf6b15e7d9c63ef7392c57494acdd252d6a585766e317ebc9d 0xb37bc267def004b3797e9dbc57daa6d7ebd9c63f36fa3da69b4f15d2e6ea7bc4ed69213c5a484f5a9326feabc004eafc013bcd0daf7bc13abcd4f5ad663d679b572ae24023abd8fb19f41237ac468d4a23ca58b04915e93d69588f591ea3d65ac8698d1d2b4589 0x4b161263e658a4ede5611b6725004eb394c6a894b1e5614c6a5886e89a52b39458f299ed2b694557a72f40123ac004f3795e7b9d0daaf394c6a5b4acdd60123bef00eaf78257abc004dab93d674c0aaf378067bde46c9d212c6b4700aaf360ba1268b592291a2738 0x4f571214d5b89579b5f23cb57a579b1f52c478a8f991f54c7b8a8b991f57fdeac5355e715d7a9c4b4ed5d8ebdac539f2751923454b5f1613d6c494b1a9222e657b0d226ad4c5b9a5366e2a3f67ce8f9af3406acdf67eaf361c626a4a8e1654c57ab4ace1253b5849 0x4b0e92d183724004f7bc12489a4b1e92e1a6259579f22d4d5c9b979a2755e6a9d579aa6d2b6a38535aa2d2d573b579b6b12b793804daaf94d57ab83049a81257cd4b5e8f0026abe579a9f54d7a8b5fb366d2b574804916697f9cde4ad64e22ca69b53572255d6c7a 0x496b51a25498b19624269def004ab3e5e69bd8f69af21db2698f295ed4b795808f37be3d64ab579f62d9facbe4f1692e3e67ac8ee96258fcebd8f5a2b26fe8bc468dca13d7a4c9baa334013adf08eaf3406abce8f5a6f13c6b474f5a92d6dac9b048d6b15dac8b) (l 0x48f37813acef4b5ad213cab698faa73403acde4b5ed262b34578a8d16436abef82cc498023abc82c48e94b6a598faa6f54b6a588fada752d7a59535e9663da9bc8ba99f402bcde09aaf7a2d68ac01ab3be2e637a8b995f12b5a4846c9ce11a25488b191e92b5934 0x8f596262a63599bedf3a4b689a00496ae6eb8cd4b0ee252d3c574ad5e297fcead4b4f1612b579a8f99ef13d6c484f66d295e9b8dabfb37a2c649a4ede9641257ae46ce0a63e657a8f1a26d2c378a4f1226d2c379b049eb799fadbc099f37a6ed9bc8b5966a2e658c 0x8758a6c1257bd4f5a9213c5b488718e6a1b62398f996341257de86d8a6a1c629b576ae311b352986d966a2b63498b58d1d7fcdae8f996f52d5a484b4de693c9b484f561322c647b8b18ded5dbc8a4f66d215d9b8a46494e22e647c4b5ad5d2d5b4800496f14d5c9a 0x531e96d3c9a4b049eaf026acef57a762d4e7d9b4f5f120013acf575b2ac03cdef005ab3d2c59384b55cf12d793c97daaf60b126a86d89a823489a009aaf58ead9c5feb3794d6a8c0495eb18ead9b8718a6a1ca2594f571253d7c58048d6f13d5b8957e6b792a4839 0x57ab62d2d3a4b8f296265e689c5ff3a753d594c4ed6a258eab9d86d896a3c64ab63f7af15e7a8c676aef23e65ab005aaf94e7a9d0daaf7d3d6a5b5bab6f15d7a9b1a6f7bd1b6a344f56d241247ac57ab2f55d9c8b535f22d5d9a8b4b5e92e3da48982984e54c5a9b 0x8ae96252b3a454acea252cab574ada91d2c5a898b59e712a37598b58e6a2da5798b295ec01257c8fd9eb12d6a5783084da1c237a8b19ead2a37584f5e92e1ca29b4f6ad9e3db69c46d64920a615946d9c913b59488f69a726fa9bd4f16a253d5a484b1652d2c5a4b 0xeb3bc03abcf4b5e9314d795c8acd5ea2b347a4ace5612c57ab4f5612e2ea69d09a737826bcde8f5927003abcd8fea77a2e67bd08deb7a2e65ad4f6692e3f67ae4b169221b237a4ada55d2d5b4982e84960a63574b2ad9c26abcd82c8daa3f67ad4b4ea6e2ba379 0x67eb2f52b7a48049eb38026bce4b1a5615eabcd8f1a268126abe4b1612d1b283953162691b28494f1612e2c63494f161242489ae08d5eb98f9acd46cdc954c6a8b531a9654c6b89531ad651836248fa9ef55e79bd8f29a2d0836124b1aa2e3ec69d0d9ef7803bcde) (l 0x4b4de6e2d637b4f15d2867bcdf8b5a2f13c5b4a86cd15d8fdeac8ad8d653d9a4c4b5ed6023bdef8b6cde94d7a89535ee291b25498b1926d2d5c4983188dc1357ab832c4962cb37a0049eae0b63574ad5e252d3c595faf2b55e7c9d8fd9ef13c9a484f669225e68bc 0x872c95c026bcf4b26d293d7b594ed5e265d68ac876c9ea1d625787595ee1d639b008ef352d7948048e6ad5e6b8d8f996312b574a4b561312b58494b669312d7b39931a26d5ebc9d535e6321c657b005af395e9acd5726e2a2d659c531ee254c7b9a97daf363f67bd 0x579b2ad2d59384b1e4ed2c6a3b87709a8267bcd049eb34236acd099ef78026abf009b37d5d6c9b4b1e8e57fadce86e895e1ca2570495eb64d689a535b2241257ce4b1e8ed2c9a3b4b5e8ee1d629a04aaf361da23657daa722ca67b4f572261c6357005af3d3d7c89 0x8f3bd5d9c8a535e96c167cde8b29224169bde006b37e3e679d4f1e9621ca2790491eb61d327a8fb5ab036acdf5bab6712c458b468d4a57fcdbe5b6b1ec13abcf048eb3c3489ac4f56d1e1c637a87195ea5e689b579b6ac236aef8ae8d1d2b67384eda91c016cdf 0x579ee321a24574e95e258fdeab4b5692e3d689c4b1e9213c6a574b569311b37284f6ad24067bcd4b522723e648d4ed5d218f9ace579b6313c7a8b4f269623e659d9be9efa1ba2794f1ad6816acef4a8d6254d7abc57ab2753b5a478f59670123abf57ab6f14d5a9b 0x8b596b21d237a4b5a5612d5c4783284940136ad4b56d1c2357bc09aaf3c0136af01aaf3e6fa9be539eaf52d9b484b19d213d594b8b591e80269cd87689ad9fadde4f6b19d3dab695feaf793cab579bea6f13d5a899be9ef67fabde8b4d2f25f68ce4f2ad255ead8c 0x86c8daa2e658b9faaf355e7a9d535e56d3d674b4b0e9622c63590048dea2ca37b9bb62f12d695b8b59eb0269bcd4b15d202bcdef8ae8da61d247a8b6cda63e6abc8b695ed7eadbc095eaf52d37ab01aaf7e3f67ab468a0e52c37584649cd12d6c594b55e692d5a89 0x8fa9a6c0123af4b0e56c03acdf4b0ea2d2c695b4b1a96c367cef4b1a9640269bc8fb1a6d2c6b59868d15c013abe535e56023acef872c9a40123ad4b5e570013bef8fad9f61b247a008ebbd2d674c8f69630023adf4ade9613d5a4c8ad8d693d478b8ba9a6c0136ab) (l 0x9baef362cb57a00496f92c7b4882d895d2b478a01af3bd2c3b584b16e252c7b5863f3ab55f9acd9bfa734127abe4ace26a3e648a4f1aa263e648b4b160ed2c37ab4b0dd262d65898b996291b6925531ad6013abce4b6b12012acef4b1a52e0ba1234ace51e3ea69c 0x86d8a263e647c8f991ed3d6b894ad16292b459a576f2252d478c86d8d1d4d7b8c5356a312d458c86d8dea1b624900496f406bcdf8fdaf353d478c535ee712d3b9a4b56e255ebd8a63f36ba2d638b63af6722d635b8b596f15d7b9a4f26d295e9a8c4f5ad3023bcef 0x8770964236adf4b1ece61cb26a8758aad2b7a59009ab3a1c62ab42848d21d626c5356a252b59484f5b11e0cb16a4f5ed612c7b4a049af7d5fabde4b116294d578987589655e7d898718e6d3e9a8d4f5e9653d57498ad91652d9b4a86d92292b573a86d8e692d7b3a 0xd226f15ead9b5326a2d5f9cde9be9ef15e9a8b8758d1e1d657c4ee69214d6c599bf27794d6c574f5711c1245bc831855e1c659a4f5f16416abcf57ef3795facde00aaf795e6d9c67eaf395d6b9c575a9ec16abce4b1e4e14d5a8b8b2922d5e6c9d579aaf12b5738 0x4b55d317fde9c4f5a530167bde4284c918ebc9d008eafd8e9abc048e6b42489cd4b565315eab9d4f16d1e0ba15757f7af26da8bc57af670016abf57eb7392d9a4b9bb26f52d458b4b51e2c1237ae8e9d2261ca69b46ce4955faecd829855c2489af04eb37d2c9a4b 0x4f5692c348bcd8fb5a720ca2694f5a56e6fabce4f565217fadbe8f695f26fa9cd5ff36786abcdf9be9f361a64578f696261d327b8f5a2ad1a352463b366e1da27b87709ea2c3457875896a3e65ac4b5652d2d574b5ff7a6e1c625a42849166fc7be57ab2360ba235 0x8b58ead2d3a8b8b592320c62574f11e2d2d3c9a8b58d663f67cd4b0ea255e7d9b8bb5ab22d635a8b695f22ca3798308daa2da3794f1a9e52d7a584b4e9622da67c8b18e263dc57b8ed95e57faebc8f6962e3ea57d579aa352d59488fb1ab55e6a9c8fa95f22d347a 0xef7be2d64898b99e752c3a59004abbd2c3a9b5fab2f4069cde4b16a2d2b5a894ace91c01257b46894d21d237b4688d152a374508deb34358bcd4ad651d1a2538829895d4d5a9c8b69af10a34128b69a6e2db69c4f1adea2d679b4b4ed662d68ab8b68ded0a2314) (l 0x4d5b00134560049e6801269a00491580123564b4e56e3fa69c8feb378023acf8feaf7a3fa69b8bb4eb023acdf08eaf7d2c3b8a8b18eac06abef08deaf8257ade8ba95ed3d574c8b2cda62eb69c8bada762ec69d08da6f22ec67d8bad9f54d589c4b5ad652d6b89 0x48d5b012356b048d5a8123456019ebbc067adf019eb78067acf019eb34067abf019eaf8067abd019eaf00679de019e7380679cd019e6f40679bc019e6bc0679ae019e6b40679ac019e6ac03679a0099e6802379a008d15801679a004de6801369a004d5bc01356e 0x59eaf01679de059e7381679cd059e6f41679bc059e6bc1679ae059e6b41679ac059e6ac13679a04d5e6813456b04d15a81279ae049e6ac12679a0495e6812479a0491a6812456f04915b812456d04915b012456b04915a812379a048da6812356f048d5b812356d 0x99e7342679be099e6f42679bc099e6bc2679ae099e6b42679ac099e6ac2579af095e6ac23679a08d5e6823479a08d1b7823459a08d15ec23457a08d15bc23456e08d15b423456c08d15ac23456a059ebbc167ade059eb3c167ace059eb34167abf059eaf8167abd 0xd15eb03457ab0d15e683456ef0d15b7c3456de0d15b3c3456ce0d15b343456bf0d15af83456bd0d15af03456af0d15ab83456ad0d15ab03456ab0d15a68345679099ebbc267adf099eb78267acf099eb38267acd099eafc267abe099eaf4267abc099e7782679ce 0xd9eb7c367ade0d9eb3c367ace0d9eb34367abf0d9eaf8367abd0d9eaf03679de0d9e7383679cd0d9e6f83679bd0d9e6f03679af0d9e6b83679ad0d9e6b03679ab0d1e6ac34679a0d16f343458bc0d162683457de0d15f343457bd0d15ef03457af0d15eb83457ad 0x19eb3bc67acdf19eb37867abef19eaf7c67abde19eaf3c67abce19eaf34679def19e73bc679cdf19e7378679bef19e6f7c679bde19e6f3c679bce19e6f34679aef19e6b7c679ade19e6b3c679ace19e6b34679abf19e6af8679abd19e6af0378bde0de2f34367aef 0x4219c510867134219c4908571281d8d16063245818c4960631248188d1606214581884d606134581849160612354188d150623144184d1506132441849150512341e337bc78bdef1e2f37868adef1a2b37868abde1a2af34689def1a27378689bde1a26f3467adef))
(n (l 0x868d1e61a3456868c9e61a3269868c95a1a324686899e61a2479868915a1a23798688da51867354619cd11867254619c9118672385d8d161632458588d15162345832d9e60ca67982e99e60b667982cd9e60a667982995e60a3679828c5a60a23698285159086723 0x8a991e62a63798a98d162a37898a8d9e62a35798a8d1e62a34698a8d15a2963454a19d152867354a19cd128573489d8d161dc679876d9e61da679872d9e61ca679870d9e61c324686e99e61b667986cd9e61b324686c915a1a65798698de61a634586989e61a3679 0x8ed916a3b64598ed915d3b9a454ede9153b79454eda9153b69458ea59e63a65798e991e63a64598e9915d3867458bb59e62dc6798b6d9e62da6798b2d9e62ca6798b2915a2c679a8b199e62c63458b0d15a2ba6798ae915a2ba3458ad9e6a2b63458acd15a2a6579 0x4f5ed153d6c454f5ad153d6a454f5a5163cb6798f2d15e3cb4568f29e2e3ca6798f2916e3ca4598f291623ca4578f2915a3c679a8f1916e3c645a8f191663c64574f1e9153c79454f1ad153c6a454f1a5163ba6798ee91663ba4588ee915e3ba4568ed9e6a3b6679 0x571a62d5c678b96d9e695b67898fd9e6a3ed6798fa99ea3ea6798f99e6a3e645d8f991723e645a8f719e63dc45b8f7115e3db6798f6d15e3da78c8f69e2e3da6798f691723da45b8f691663da4578f6915a3d679a8f591723d645b8f5916a3d64598f5915d3d7c45 0x5bb35e56ebd895baf5e56ead799b7226e6dc7ab9b71e6e6dc79a9b6e2726db7ac9b6de726db79a9b6a2726da79c9b69e6d6dbc895b6f1e56dac795b6ade66cb79a9b29e6e6c779b5b2ae256cab799adde6a5f679a9799e695d698c575a62d5d678c5759e2e5c679a 0x9bedeb26fb79e9bede6a6fa79e9be9e766fa79c5bf7a256fde799bb62b26ed89c9bb5eb66ed7ac9bb5eae6ed79c9bb5e6e6ed79a9bb22766ec7ad9bb1eae6ec79d9bb1e6e6ec79a9bae2766eb7ad9badeb26eb79d9bade6a6ea89d9ba9e766ea79c9ba9e6d6ecd89 0x5f6f2257dac8b5f6b2257dab8c5f6ae257d9c8b5f66e327cb89a9f2a26d7cab899bfa2b66fe8ac9bf9eb66fe7ac9bf9eae6fe79d9bf9e726fe79b9bf9e6a6fd8ae9bf5eba6fd7ac9bf5eae6fd79e9bf5e6a6fc7ae9bf1eb66fc7ab9bf1e7a6fc79a9bedeba6fb7ad) (l 0x5faf6697ebd8c5faf6257ebc8d5faf2257ead8c5fab62d7ead895fab2357eac8b5fab2257eab8d5faae317eab895fa76317e9d8b5fa72357e9c8b5fa6e357e9b8c9f722ae7dc89b9f7226a7db8ac9f6e2727db89a9f6a2f27da89c9f6a26e7d98bc5f6f2697dbc8a 0x9ff633a7fb8de9fea3797fde9a5ff7a317fde8b5ff7a257fce8b5ff3a257fcd8b5ff36257fbe895feba267ed8bc9fb62b27ed8ab9fb62727ed89b9fb626a7ec8bd9fb22b67ec89d9fb226a7eb8cd9fae2b67eb89d9faa3367ea8bd9faa2757ecd9a5fb362d7ecd89 0x8fa9af01269ce4f2ad9d2c3b578faaf355e69bd8fe9a797f9ecd4b0e55d2c398b008eb3a1c327b0048ef23ec6ab0d9efbc03abef4b1ae2403abce08eaf38023abe08eafbe3eb69c0491aba3db45c8acd9e54d7a5c00495bc01256e00495b401256c00495ac01256a 0x5356e692d3b898b5a2713c584a535ee253d7b4a63a72b53d5b4a8b996f62c635b4b572253d7c5b4b1e9612c3b9a4b4f2263f6bce4f55d2a6feabd008db783457be8f5a26a3d689b4ad20e62e648b8b98e6a2a74899759e683579ad04eafbe1ca26987289ae3ea6bd 0x5faf6292c574a4b16d2a1d625b4f66a315fcdae57af6695ebdac4b120e98ecd9a005af7d2c7b3a4b26cea1db236004ef381359ab4f5e9612d574a4b56d2a1c625b4b5ed282347ab4b668f12d9b3a4ad20e95fcead57f7ab12d478a0491af61b63494f16e693c7b45 0x468d6260c6135535f26d5e6b9c579ae755e6d9b04967352c5b38876896e1db2594b1a8e12d793b4b56ce21ca25b579b26c12adef8b28d212b6a394b2ace55e6d7b877095d2d8b3946da8a17fbc895fef6261b63454b6ace64c689a4b668ec25cdef4655c8d3d6c89 0x57e6b395fbdce535ea6d3d6c4b4b5e96d5fcebd57f7aae1c63474f1a56e3ea45957e7b363e69bd4f16a6e1c659b86589154d6a588f691612c7a5b4b1e56e1da27905a77be1a628957f36f92c478b0491ab00236cd57b36ad3d6a794ae6921091248575f2ac0135bc 0x9bf673a6fdabc57a6e301279ad4edaa261a634904d166869bcde57a6f355fbecd8f9916d4e7b9c008d6f91b6a350491b794d6b59535ae254d6a5b46cdd1413abdf8768d6d5e7dbc57e77395d67bc579eaf21d657a875966d7fabce57db6ad5f9bde9be9e6c167adf) (l 0x87708d81235ad004d6ad3d579b0d5f7bd2c574b8728d660b1457531e9663dc589535ad614d6c58872c8d52b35494b2ad252cab48049eaf51b6a488758eac01acef04d5ef12d584b4b5e9203589bc4b6ad261ca27b059e6f802356e4f16e263e648c8718eae1b623a 0x5a737816acdf8fa95ed3c67585baae754c598b46d5c914e6abd4f1e62d3c598b8f195e53c5a8b8fb5aac3579bd82c45aa1a6479535e6f13d5a8b4f5662e1a64894b165220a12698fb5a6c1269bd4f6b1a60cb23a8f71a6e1dc26983048e93b69574b26d221da29b 0x8b5926a2c634b46d9cd12b69348318d5e1c24568fdab352d3a89818448c26acdf8bb59f22dc69b8b70da52dab690049eb27fc8de4ad691c2357ac8b70de92d3c8a8b715e80127bc4b5ad1e0a61358fdaaf001356a8ee91e416abef006af7d3cab5805aaf7e0cb236 0x4b1662e2ca39b579b224067ace4b0e96d3dac484a95cd10a35124219cd4067def4b4ed622b65798b68dae2da67b00da7352d5a8b019f3be5f689a4b6b1a60cb12a8bb5a722ed69b8b69a722ed6ab04daaf426abdf8b68e6e6da89b4b4e96d2d3b8a8fdaaf6bfecde 0x9aaf3826abef8bb1aae1c237b8f591e62e648d4f522713cab5900eaf7d4c7b594b5a96d2d6a8b4b4e62e2e657a830c498012cef004aafa0ca123004afbe2e65ac53a72f53d574b8b18d693c795b4f66d622ca3574ed9d623e679c8fdab3a2ea57c00496b93d798b 0x8b0d1ea1c247a4f169254d7c894b16d262e648c8b991ec237abc4b0ed662ba3578fdaaf94d7c8a8b996763d64bc4f66d322d639c8b58e315f6ead4ad69252cab588ba95f62da3698b28d6e2ea6bc8ba9af61ca36b8ba9a722ec36a86892266ea8bd535e62d3c7958 0x12d6c89830d9e54b7a598a8cde57f9dce8fe9a755d69bc4b4e56023abcf4b0e5612c6a49 0) z z z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x12350134589c234b016a4bcd589b136a589aabde579c9cdecdef9abc57ab2457126a79bd6bde8acd79cd57ac89ad67cd579d458b7acd013689bc9bde489c89bd6bcd236dacde24589abd79bc7bcd9acd12364579489b7abc6acd236c6abc579b8bcd0126235789ab348989ac12342349234889cdbcdeabcd236b9bcd4589236a 0x123a479c013501246cef26bc458a3bcd589d2358045878cd3acd69cd16ac23ad49bd5bcd257abdef247948cd489a59bc59ab89de145849bc348a1289236e24597abd6ade49cd236957ad23acacef124567bd458c237a67bcbcef9ade6cde26ac23ab48bd8abd2489489d357a6abd235957cd8abc48bc57bd023457bc02360123 0x1349016b48ad234a59de59cd4abc459b128a58acbcdf235a348b237937ac245a5abc8bde89ae16bd59ad67be49ad48ac6bef3abc69bd6abf5abd167c16ad234c67ce457b257c1359237b457a479d125769bc26bd257b79de248a238967de013a245b13ab7bde8bcf067b267b479b36ac026a26ad6ace126badef1259357b49ac 0x45bc59ce9bce3abd45bd036a169c248b69de57de39ac249a37cd89ce258957be4acd59ac249b238a79ad79ac79ab689d689c67ac67ab579a23457abe12ab235b1258067c06ab127a379b16ab37ad5acd16cd39ad67df67bf136b379dabceacdf358913ac59bd7bcf267a79ce12ac127935798ade369b169b369c03482abc26ab 0x5789479a4789456a3678356e356d356c356b356a346d346c346a345a34572679267816791345067913479cef125a349b126c06ac8ace016c1abc49ab248c289c89be289b389d389b39bc357c57ae124937bd124816bc58ababef245c569b367a4678567869ad69ac69ab689b67ad679d679c679b379a36793459345837ae258a 0x5abe56bc023547bc57ce036c389c2acd39ab8bce379c678c349a468c389a78de167a456b78ce78bd78bc578d578b578a569d568c568b567d567c567b567a478c478b457835783478256d256c256b256a2567246b246a2356234612561246014678be578c79af79ae78ad78ac78ab789e789d789c789b69af69ae67af67ae678b 0x37af9bdf7aceabdf012a269b68ac135a12ad6cdf6adf67cf345b9ace167b358a28ab 0) z z z z z z z)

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

private def initPktList : List Nat := [0x3456, 0x679a, 0x689a, 0x789a]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 6 7 9) false) fun s =>
  bindOpt (addLit s (tri 6 8 9) false) fun s =>
  bindOpt (addLit s (tri 4 5 6) false) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 7 9 10) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x64067 0x12013 0x65069 0x10015 0x13015 0x13021 0x5086a 0x6606b) (l 0x32862 0x46884 0x47884 0x628bc 0x8790c 0x8c916 0xf09de 0x132a62) (l 0x8d916 0xba970 0xf19de 0x133a62 0x181afe 0x5186c 0x6706d 0x6d06d) (l 0x910db 0xa0123 0x8d918 0x750dd 0xa1125 0x760df 0x930df 0xa20df) (l 0xa2127 0xc8183 0xd0982 0xd1982 0x1079f0 0x1089f0 0x149a74 0x14aa74) (l 0xd9982 0xda982 0xda9b2 0x1109f0 0x1119f0 0x111a20 0x153aa4 0x1a1b40) (l 0x1fcbf6 0xd0990 0xd29a0 0x1099fe 0x109a0e 0x149a82 0x14ba82 0x14ba92) (l 0xd99a0 0xdc9b2 0x110a0e 0x113a20 0x155aa4 0x1a3b40 0x1febf6 0xd29a2))
(n (l 0x109a10 0x14ba94 0x199b30 0xdb9b4 0x112a22 0x154aa6 0xda9a2 0xdc9a2) (l 0xdc9b4 0x111a10 0x113a10 0x113a22 0x153a94 0x155a94 0x155aa6 0x1a3b42) (l 0x1febf8 0x8404803 0x9c07803 0x33417803 0x36426803 0x9805 0x78c0f805 0xc0c0f805) (l 0xee40f805 0x33c19805 0x36c28805 0x3482b 0xa807 0x36c29807 0x3582d 0x36831) (l 0xdc867 0x113867 0x155867 0x1a3867 0x1fe867 0x8ecd1867 0xafcd1867 0xb5508867) (l 0xdc508867 0xe254a867 0x8f4da867 0xb04da867 0xd74da867 0x104cda867 0xb5d11867 0x10a511867) (l 0xe2d53867 0x110553867 0x116da1867 0xa809 0x46c10809 0x5d410809 0x78c10809 0x99c10809) (l 0xc0c10809 0xee410809 0x33c1a809 0x36c29809 0x46c1380f 0x5d41380f 0x78c1380f 0x99c1380f))
(n (l 0xc0c1380f 0xee41380f 0x3441d80f 0x3742c80f 0x37c3081b 0x3582f 0x6e46c84d 0xd1c6c84d) (l 0x8d813 0xba813 0x37c3181f 0x36833 0xdc869 0x113869 0x155869 0x1a3869) (l 0x1fe869 0x8ecd1869 0xafcd1869 0xb5508869 0xdc508869 0xe254a869 0x8f4da869 0xb04da869) (l 0xd74da869 0x104cda869 0xb5d11869 0xdcd11869 0x10a511869 0xe2d53869 0x116da1869 0x8d815) (l 0xba815 0xf1815 0x133815 0x181815 0x1dc815 0x49c32815 0x60432815 0x51463815) (l 0xe0d32815 0x3742d815 0x37c31821 0x36835 0x6e46f861 0xff46f861 0xdc86b 0x11386b) (l 0x15586b 0x1a386b 0x1fe86b 0x8ecd186b 0xafcd186b 0xd6cd186b 0xb550886b 0xdc50886b) (l 0xe254a86b 0x8f4da86b 0xb04da86b 0xd74da86b 0x104cda86b 0xb5d1186b 0xdcd1186b 0x10a51186b))
(n (l 0xe2d5386b 0x11055386b 0x116da186b 0x71 0x9b 0xa7 0x42 0x192) (l 0x200 0x284 0xd3 0xd991b 0x11091b 0x15291b 0x1a091b 0x1fb91b) (l 0x11a975 0x15c975 0x1aa975 0x205975 0x1679e3 0x1b59e3 0x2109e3 0x1c1a67) (l 0x21ca67 0x229b03 0x6f865 0x6d493865 0x88c93865 0xa9c93865 0xd0c93865 0xfe493865) (l 0x8dcc0865 0xaecc0865 0xb44f7865 0xe1539865 0x52c7688f 0x8e4c788f 0xb6519969 0x6f) (l 0xa5 0x38 0x3a 0x6e46e85b 0xdc86d 0x11386d 0x15586d 0x1a386d) (l 0x1fe86d 0x8ecd186d 0xafcd186d 0xd6cd186d 0xb550886d 0xdc50886d 0xe254a86d 0x8f4da86d) (l 0xb04da86d 0xd74da86d 0x104cda86d 0xb5d1186d 0xdcd1186d 0x10a51186d 0xe2d5386d 0x11055386d))
(n (l 0x116da186d 0xb651c8a3 0xe355e8a3 0x11e9b9 0x1609b9 0x1ae9b9 0x2099b9 0x16ba27) (l 0x1b9a27 0x214a27 0x1c5aab 0x220aab 0x22db47 0xb651d9a3 0xdd51d9a3 0x10ad1d9a3) (l 0xe355f9a3 0x110d5f9a3 0x1175ad9a3 0xe3d6aa11 0x11156aa11 0x117db8a11 0x1185c4a95 0xb651e9b5) (l 0xdd51e9b5 0x10ad1e9b5 0xe35609b5 0x110d609b5 0x1175ae9b5 0xe3d6ba23 0x11156ba23 0x117db9a23) (l 0x1185c5aa7 0xb651d9a5 0xe355f9a5 0xe3d6aa13 0x1185c4a97 0xb651e9b7 0xe35609b7 0xe3d6ba25) (l 0x1185c5aa9 0xe3d6ca39 0x1185c6abd 0x1185c7ad3 0x440d002 0x8c17002 0x3419004 0x8c19004) (l 0x2c1a006 0x8c1a006 0x840382a 0x9c0682a 0x882a 0x7c0282c 0x940582c 0x882c) (l 0x3c01830 0x6c01830 0x9c06830 0x19408866 0x1dc0185c 0x1dc01866 0x1ec02866 0x20405866))
(n (l 0x1f403866 0x46c118f2 0x33c188f4 0x32c158f8 0x338f8 0x37c2e910 0x33910 0x68c33952) (l 0x68c3396a 0x68c339a6 0x84433a14 0x84433a28 0x941a008 0x982e 0x9c07832 0x19409868) (l 0x1f404868 0x20c07868 0x22c0d868 0x21409868 0x2340f868 0x33c198f6 0x36c288f6 0x46c128f6) (l 0x3742b8f6 0x348f6 0x464078fa 0x46c0d8fa 0x334178fa 0x364268fa 0x46c128fa 0x3742b8fa) (l 0x348fa 0x36426912 0x43c09912 0x36c28912 0x37c2f912 0x5d412950 0x5cc07954 0x68c34954) (l 0x68c3496c 0x68c349a8 0x784079c2 0x844349c2 0x84434a16 0x84434a2a 0xa5434a9a 0xa5434aae) (l 0xa5434ac4 0x1940a86a 0x2140a860 0x2140a86a 0x2341086a 0x23c1386a 0x31c0a8cc 0x46c138fc) (l 0x688fc 0x3742c8fc 0x37c308fc 0x358fc 0x52c508fc 0x43c0a914 0x36c29914 0x3742c914))
(n (l 0x37c30914 0x5d413956 0x5a40a96e 0x6e46c96e 0x5a40a9aa 0x5d4139aa 0x68c359aa 0x78c139c4) (l 0x75c0a9dc 0x844359dc 0x89c6c9dc 0x78c13a18 0x84435a18 0x84435a2c 0xa5435a9c 0xa5435ab0) (l 0xa5435ac6 0xcc435b7a 0x4786c 0x49c32916 0x51463916 0x3742d916 0x37c31916 0x36940) (l 0x5a4d00ce 0x5a4d9116 0x5a4d10da 0x5a4da122 0x5a4dc140 0x60432970 0x67c63970 0x6c487970) (l 0x68c36970 0x6e46d970 0xba9ac 0x604329ac 0x63c479ac 0x67c639ac 0x68c369ac 0x75d070ce) (l 0x75d10116 0x75d1a170 0x75d080da 0x75d11122 0x7bc329de 0x834639de 0x87c879de 0x8ccb49de) (l 0x89c6d9de 0xf1a1a 0x7bc32a1a 0x7f447a1a 0x83463a1a 0x8ccb4a1a 0x84436a1a 0x8e451a1a) (l 0xf1a2e 0x7bc32a2e 0x84436a2e 0x96d490ce 0x96d52116 0x96d5c170 0x96d671de 0x96d5d17c))
(n (l 0x96d681ea 0x9cc32a62 0xa4463a62 0xa8c87a62 0xadcb4a62 0xb34eba62 0xaac6da62 0x133a9e) (l 0x9cc32a9e 0xa4463a9e 0xadcb4a9e 0xb34eba9e 0xa5436a9e 0xaf451a9e 0xb4c51a9e 0x9cc32ab2) (l 0xa5436ab2 0x9cc32ac8 0xadcb4ac8 0xa5436ac8 0xcfc87afe 0xda4ebafe 0xe052dafe 0xd1c6dafe) (l 0xcc436b3a 0xd0c36b3a 0xcc436b7c 0xff46dbb4 0x69476982 0x6e46f974 0x8e4c79f0 0x8e4c7a0e) (l 0x89c6f9e2 0xaf4c7a74 0xb4cfea74 0xaf4c7a92 0xb4cfea92 0xd1c6fb02 0xff46fbb8 0xdc982) (l 0x8451e1b2 0x84d1e1b2 0x8ecd19f0 0x8ecd1a20 0x113a34 0xa55601b2 0xa556b220 0xa556c234) (l 0xa5d6c234 0xafcd1aa4 0xb5508aa4 0xb5509aa4 0x155ab8 0xb5508ab8 0xb5d11ab8 0xb5509ab8) (l 0x155ace 0xafcd1ace 0xb04daace 0xafcd2ace 0xcc5c52a4 0xcc5c62b8 0xccdc62b8 0xcc5c72ce)))
open T8 in private def ml1 : T8 := (n
(n (l 0xccdc72ce 0xd6cd1b40 0xdc508b40 0xe254ab40 0xe254bb40 0x1a3b54 0xe254ab54 0xdcd11b54) (l 0xe2d53b54 0xe254bb54 0x1a3b6a 0xd6cd1b6a 0xe254ab6a 0xd74dab6a 0xe2d53b6a 0xe254bb6a) (l 0x1a3b82 0xd6cd1b82 0xdc508b82 0xd74dab82 0xdcd11b82 0xe2d53b82 0xdc509b82 0xdcd12b82) (l 0xf9e30382 0xfa630382 0x109d08bf6 0x10fd4abf6 0x116598bf6 0x1fec0a 0x116598c0a 0x10a511c0a) (l 0x110553c0a 0x116da1c0a 0x1fec20 0x116598c20 0x104cdac20 0x110553c20 0x116da1c20 0x1fec38) (l 0x116598c38 0x104cdac38 0x10a511c38 0x116da1c38 0x116da2c38 0x1fec52 0x1044d1c52 0x109d08c52) (l 0x10fd4ac52 0x104cdac52 0x10a511c52 0x110553c52 0x10a512c52 0x110554c52 0x84d1e1b4 0x8ecd2a22) (l 0x89ca5a36 0xb4d5f1a2 0xaf56a210 0xa5d601b4 0xb4d601b4 0xa5d6b222 0xaf56b222 0xa5d6c236))
(n (l 0xaa56c236 0xaad6c236 0xb651ca94 0xafcd2aa6 0xb5509aa6 0xb651caa6 0xaaca5aba 0xb5509aba) (l 0xb5d12aba 0xaaca5ad0 0xafcd2ad0 0xb04dbad0 0xdbdad1a2 0xe1dad1a2 0xd65b8210 0xe1db8210) (l 0xd65c4294 0xdbdc4294 0xccdae1b4 0xdbdae1b4 0xe1dae1b4 0xccdb9222 0xd65b9222 0xe1db9222) (l 0xccdc52a6 0xd65c52a6 0xdbdc52a6 0xccdba236 0xe1dba236 0xccdc62ba 0xdbdc62ba 0xd1dc62ba) (l 0xccdc72d0 0xd65c72d0 0xd1dc72d0 0xe254bb42 0xe355eb42 0xe3d69b42 0xe254bb56 0xe2d54b56) (l 0xe3d69b56 0xd1ca5b6c 0xe254bb6c 0xe2d54b6c 0xe355eb6c 0xd1ca5b84 0xd6cd2b84 0xdc509b84) (l 0xd74dbb84 0xdcd12b84 0xdd51cb84 0xfa62d342 0xfa62e356 0xfa6222d0 0x103e222d0 0xfa62f36c) (l 0x103e2f36c 0xfa630384 0x103e30384 0x109630384 0xff630384 0x1185c3bf8 0x1185c3c0c 0x117db7c3a))
(n (l 0xfe1ef 0x1acb56 0x1500b 0x1700f 0x1701b 0x1a015 0x1a021 0x8c914) (l 0xb996e 0x35860 0x8d914 0xba96e 0xf19dc 0x133a60 0x8a06b 0x4285a) (l 0x46862 0x8b06d 0x91117 0x47864 0xc617f 0xfd1ed 0x9311b 0xc0175) (l 0xf71e3 0x139267 0xc818f 0xff1fd 0xd0175 0xd019f 0x149291 0x9a127) (l 0xc7181 0x140273 0x11ca36 0x15eaba 0x1b7b6c 0x2f016 0x2c00e 0x3001a) (l 0x2d012 0x3101e 0x32024 0x2d014 0x31020 0x32026 0x11b182 0x15d182) (l 0x2111f0 0x1c2274 0x11b182 0x11c190 0x15e190 0x1ad1a0 0x16a20e 0x1b820e) (l 0x1c4292 0x46c0d803 0x5d40d803 0x78c0d803 0x99c0d803 0xc0c0d803 0xee40d803 0xe2c0929f23223867826))
(n (l 0x38b11ca7c1a0fd 0x2100f86b 0x34418c93916 0x23043e33ca79a0026 0x43e5a652dc6b8b31e1b54f9a2 0x1c694b7161b56cad387d0a908237 0x52cd91a51f83e07d0eb 0x8c01b568ad4) (l 0x2301cb2d3a002 0x118036ad37122380480e31eb2ccd33a 0x1c6c600dab4e1f2bf 0x118036ad587caf8d6ac1 0xe341a38b54c6d407295522acd4f826 0x1c6c600da848d1acd36a52c07388 0x38d8c01b569c3e 0x1c5ad30121481388f) (l 0x29459a03c1300c 0xe363006d5a6e24011b5 0x64e2d69a94004b04d90050a0b351c00f 0x40246c8fa 0x1c6c600dab4dc4802 0x14b34822c138fc 0x38d8c01b569b89 0x1c6c600dab4c17803) (l 0xe34cf91a35a03c639b2 0x71b18036ad3 0x8c01b5c780e35a3f5c4809 0x118036ad201c68d600fd 0x22e8e85da3d5ac675b9914 0x11803680e346b010988f 0x3001caf0d90f80d4694cf803 0x38d8c01b4071a3) (l 0x71a1b5c79a26e086c018fd 0x72391f81951118f 0x38d8c01b407213 0xe3436b8f34400c7ea11 0x38d8c01b407003 0x23006d5a4689090021063ecd62d9 0x1c6c600da0387e9a1 0x67b4671e20caead83408422d0cc) (l 0x6d71e57413ad88b4dc46682f 0xdab49c780210657413ad8340dcd0d45a 0x5b0af107444 0x71b1803680e 0x71a1b5690de12e23c7da1a 0x71b18036883 0x4606e4b5876222 0xe363006d35a3e8d1b72) (l 0x1b871e6b51d14a 0x8c01b5c78de056dcc0da21 0x1c6c600da6b47d1a3 0x38d0dab48130021043e88c0cc0c23acd00c75b088865220 0x38d8c01b50d9ad 0x71b18036a1b 0x71a1b5690261048696c18e 0x38d0dab49c78260042090d0fb) (l 0xe363006d 0x35344d1c01809 0x5e00c8a08b5aedbe229fd 0x511a2028450c6808 0xc26783181455698930145 0x1558df 0x6ea8ecfe38a 0x57d6886c5b0e3da186b))
(n (l 0x354cd0c0dc5b 0x71eb4e229fd 0x68eb4d080ed26b114fe003 0x34771eb4d6ac45 0x1a3b8f5a6b55819fc 0x2343b555114471100751b2 0x1a39353f818cdb809 0x68ee3d69ad5) (l 0x1a3b8f0071111d9b80280380d1fc 0x68ee3d698038888ecdc065 0x2c00c 0x89069 0x2d010 0x1c3b84 0x15f1a0 0x32022) (l 0x169ad0 0x2b00a 0x11d1a0 0x6880f 0x1a3b8f5a600d6c444 0x68ee3d698035b08f40a23b 0x68e778ee0033d44391e81433ae34c71b7 0x1a387604a5085d98e3106285e99d) (l 0x3473bc77001ad804a7a8d29af2842ecc72be310628cf814 0x34771eb4c01ad8 0x1a3b8f6ae00d1b0bb88a3b0db9b9 0x6671ed5c0196e46c7f1811b521c6dcdc135 0x34771eb4c0199c 0x288b701436a88905808 0xd1dc7ad3006050dc23c 0x23400c8b1a531e6740a1b2) (l 0x1a3b8f5a600cdb809 0x5eb4cf880331b17041c45 0x68ee3d69803 0x1c7b575a81900d98316a7b917444 0xe3d8106488a6d62e2d7 0x34771eb4c75084 0x3438f0042148b11488882d1ea3a 0x6871eb4d6a1dc0043184281422c5c18114b34a1908a444) (l 0x685a6d5c010852961917f2d6268229dc236 0x1a2300021d47f0dc2d836a4d0450bb 0x1a3b8f5a63a981064 0x3438f5a80082688522c52cc18bb8885b08a2d9 0x11c84c751168a418d1da22 0xd1dc7ad3 0x34771ec0c75c44 0x34771ec0c75ad5) (l 0x1179681dc034778298850c66d09aa27 0x68ee3d818eb 0xba1fd4265c010234 0x1a3c528c03a8dc2d03bc0811e9b5 0x2290ea5ac4586f222 0xba1fd4265b80d234 0x34771ec0cdc445 0x34771ec0cdc2d8) (l 0x68ee3d819b8 0xd1dc7b03 0xd1d81003478508a5a2546f114cec52 0x34771e00cdc8bd17652d1299d 0x1a3b8f3720200a14b 0x1a3b8f3720200a2d7 0x1691fd0065b8ef1b946c3adb84602d4069551fa 0x8e2dc5c0dc8851b9181550b900cd58260c7))
(n (l 0x6f16e1b021499006098604128eb 0x1a3b8f3720200a236 0x6e401806048e3e301de3b85c0d2347 0x6e404080028529c79f0 0x1b971e52812006 0x6e401b8f29409042c61 0x1b9006e3c04a26 0x1b90060256c0ec) (l 0x6e40180944eb60a538b 0xdc80371e0256c2a8 0x1b9006e3c04ad8 0x37200dc7809 0x6e401b8f5b318032227 0x71f1811338a 0x372020a58eb 0xdcad62968d093974) (l 0xdc80371eb6630064 0x6e401b8f8c0195a32d7 0x1b9006e3d6cc60 0x37200dc7ad9 0x1b9006e3e30a34 0x3720216c4612e0528932aa 0xdc80371f1847681a 0xdc7c611da39c0da97) (l 0x1b9006e3e308ed 0x37200dc7c61 0x1b9006e3c0d015 0xdc80371e050a11dc4663a8b2b8a 0x3500835e068829dc3bc67cd2a3b 0x6e401b8f034600ee064 0x6e401b8f034600ee0eb 0x1b9006e3c0d1743b83a8b2935) (l 0x1b9006e3c0d180 0xda86104e6055316e 0x37200dc781a 0x3720216c460604789dc0601bc5c0ee085 0x6e401b8f 0x1a80322ce396cace 0x470030a68d15c15124684dc5174 0x2388b2b844484c6f38c) (l 0x8e00645829ab82a302911123426e28750de 0x6e4018850a68d1529fb 0x37200c42808468a94b7a13 0x37200d08060 0x71c7346d3545543b493460 0x6e4018850108d11096f 0x37200ce6ad75a65b96aab8 0xdc80304e898fd16e5731840d210) (l 0x1b9006898b72b98c2068fe1b6 0x37200d1a0832e8b55c6860 0xdc80844c5b831981 0x1b9010734fd16e8c0b2d3001a0ca3ac9a9fc 0x372048041cd4687e96996e17318165a6003418c328eb 0xdc80310a0211a221 0x37221404234 0x1b904e5b8759a40347e841a26448845c438c) (l 0xd400d1aa126eb18508a61 0xdc80301003882a35284529091a40c6196309fa 0xdc80310a02075865 0xdc80310a02075c60 0x60c428532dcae4318648c202d3fb8d 0x3728e8428082dcae45d9a40c6190cfc614c0e18cd80b 0xdc80310a020759fa 0x5b23a831b8c44e99931181))
(n (l 0x35003285185a1a61 0x1b95b2048041052e850875063034981c6164 0x1c72d928452d09aba 0x58118509abb302dcd053b8 0x1b90065b8a14610c8aecc0861 0x6e442808 0x1b9006214a1460 0x6e40180928518509a26) (l 0x1b9006214a1213 0x38e5b252d12aba 0x6e401885 0x1b900650dc68ea 0x37200c7594b 0x6a00c42175 0xdc803286e35132ba 0x37200ca1b8d) (l 0x1b900650c04ad6 0x37200ca1809 0x37200ca1aba 0x35003287184b701546c4915da27 0x2f00605508a0b46ce115db71 0x37200ca185a 0x6e401943 0xdc8de17a888b7015) (l 0x6e401a368be09d1316e 0x6e401a10 0x37200d1b45f 0x1b90071851b014 0x37200e30a36 0x10850912a26 0x37200e30a13 0x6e401c61) (l 0xdc803 0xae302be26603c5daab 0x373180049333f603ca1226 0x3728d5b596d 0x1b901e8d56c2ba176e242c864 0xdcc601b8458078ed2848d4b82b8 0x38d0b64cc07b8f2d8aad812a93bc6dd12864 0x1b98c02100a142) (l 0xdc8091d603d6a94b 0xdcad31ce2f12d026 0x22c43911026 0xdcb8d01e50d5d827 0x1b98c0050048eb3f603ca1ad3 0x3731807582603ca8cef14a1788dd6c2fe 0x358c002553971 0xd6300091da5d14a971) (l 0x23038d52a3a4b8354 0x1b90b603d813b857460547b896d6778f7a37 0x37318042014 0x35c5a889a2e14a 0x60d8106416a06d6a38f45cfa5abc44 0xdcc6010806cc096d 0x23c604ee03214330252db6a27 0x1b98c021007943) (l 0x1b98c02100794b 0xac421e20c806c76b8f3de8dcdb861 0x3731804200f 0x1b98c02111338e 0x1b98c0211130bd 0x37318042226 0x1810bb17822954b8b 0xb441b8f296b60c6aab))
(n (l 0x373180420ea 0x3728d5b596f 0x6e630084 0x1b98c072cdb96e59689a1488d 0xdcc601066dcb738a 0x6e6301742e050955021 0x1b91065c06f2aa71208113981 0x472aa44e894c0236) (l 0x36a4581035470ea04fe81b814b5cfd294 0x364600124585e932570d51ab13511a8d8a68ec 0x373180e5a266a8235310ed 0x11805e9740c4a55c2b54 0x1b98c02f555021 0x37318041932 0x1b98c0080b8806 0xd520522624ce3db6a21) (l 0x6e630083 0x37318099821 0x37318010171 0x471165542ed69826 0x6e630133 0xdcc6071e7ec322aa 0x1b98c009d55943 0x60c4280d71e7ed1a8642d814431ad9) (l 0xdcc60 0x6a214ff8078846362fb6f 0x1b971c208428ea 0x271c208429de1b450873850 0x372e38410854fe09d48b83 0x1b971c20842a73 0x1b9104214a506526a01cc6b87 0x372e3841085) (l 0xb003225e70a4cc2fb8c 0x96c80f770a54a52620b64cdc616c46c5a092225 0x2c0036ee1333337d22d4c0a265aee09b82bb 0x6d40d864302b5d2f061 0x1184323b84cc84c5a94344cb5c30223 0x1b971c06c32174770998a5a13666fa45a933 0x372e3841027 0x1b971c208c02662e07793138c) (l 0x1b971c208c02ba 0x6e5c7082 0x1b91d602442821 0x372e38b894a 0x372e38b88ed 0x6e5c7171 0x5da6617822912ad7 0x1b971c19075008) (l 0x6e5c721d036adcb3b83 0x37240c32297012874b601b5a23a53138d 0x40246201a 0x372e38320ea 0x372e3832020 0x1b91063ac10809 0x372e38322bb 0x6e5c7064) (l 0x372e391381a 0x6e5c7227 0xdcb8e 0x6e4a5b8c 0x37252cb8ad8 0xdca2a28249875013 0x6e4a5971 0x37252d13942)))
open T8 in private def ml2 : T8 := (n
(n (l 0xdc82746a8dca1c2b 0x6e541c2a01263442b87 0x6e4a5a27 0x6e4a5865 0x6e4a58bb 0x6e4a5ad9 0xdc94b 0x1b946e5c0c08b5) (l 0x3726000a062 0x6e46d180012b3155864 0xdc970300025662ab 0x1b96e85c042aaa 0x1b9 0x11856714a26a024ef08d 0x38f8c28586e069 0x1c7b4622c758cf026) (l 0x38f8c25281a82c 0x38f8c26d11d86a44085801008 0x230ace42c008049de7ecb51c619e31a8413101b 0x40244601a 0x59ce2c1aa160040248bad4036e30cf210 0x202a68ccf06b 0x40206f0840c8afc342b371e8e4ee1da228b5953b8b 0xfa378420643b48940d94a) (l 0x40206f0840c8afe3091221cb5d1cb8b 0x40206f0840c8d6c344614bc7696ba3927ee289301b 0x2010378d199e 0x1f45abb81bc190424603b87815f227 0x40206f1830c91816b1dc3c0af8ed01b 0x409ca28845ac7708a01a 0x8040de0c91816b2cf 0x3c4c084729505ab38870e834a7751e8eb) (l 0x16ae3430126 0x3238b3de76c0d9dc7d20ad11861 0x5acafa2f14a 0x2a1f44729505b1816b2d459caf8ee8eb 0x2d4f12958c0e143036a 0x10081bc192302d6 0xab8648c0b5c15aa556606cf72d8 0x1f5330de0c8212302bf036690c7ad9) (l 0x16add430126 0xb54ccc08d18648c0afc0d8bc426fa553ad9 0x543202f54aaf44585b31a3b56cb8b 0x40206f0648c076967abf 0x60c322118c00ad5f01b5b23acf7061 0x2a4610882d5ae3ac7438f 0x643e2b5c1581b7d2b4430b8f 0x10080c87c6302d70d0af80d8bc426fa568861) (l 0xb577118015ad952e49dc7c45578d043ba3d 0x201060c321f18c0b5c342be036b64751ee 0x10088c00ac452d934ae143012771eaf222a3d 0x17433e0b6302cf1863ac41ad8 0x5a1856cb8f303115a0a3d 0x3e9183061914aa1105f181678611d620d6cb8f 0x40206f1160c9180ed2cf 0x2d48d2204741814bad8) (l 0x1184408e875ad8 0xfa9986f0641091813201b1d663d6cabf 0x16a468321f18c0b5ced81b34aa5c15ad8 0x10080c87c6302d70363a8ce861 0x2a68c3202f8c022c2d8eb31ab6552abf 0x10081bc45832460 0xc83ad67126 0x2010378324610363ad6b38f))
(n (l 0x2010378324610363ac99ad6 0x1183463ad6c220 0x2010378324610363ad132d6 0xc83ad6c926 0x1180c88463081b1d68e9c7061 0x1830c91840da2346ee3cf7861 0x16a181ad126 0x2d4ba1e24ccee0d18643e21363081b2966954bb337d20aca1ad6) (l 0x16a469dc1a30c87c63081b52e84d6bb8f 0x216a60c320848c206c08a13666b5d6c861 0x16a5d13318309b18509b8e5a2181111b5 0x2d5333335b28e830374 0x77118509b8e24e8f5baa08 0x5426c617d20ac93a3d6ea484f7aa7 0x28a190168c31d6e3d6b126 0x8c2b59c694a) (l 0x3c467c168c35b0e3dc61a4 0x4601688b1d63b51e9a5 0x1e21db1122ead6 0x2340be3088b1dab65132d6 0x19f05b18461a3d582691ba9b3 0x40206f116 0x8040de1d619230ad8 0x8d1151da0b51d2d8) (l 0x3322e454322954220bcc1c60424b6430b8f 0x40206f0eb 0x201037832461 0x8040de 0x20111856b01a 0x1008230b5d1c81a 0xa8844448e48a010 0x10081d6b608b461) (l 0x7d3c489863460344dc960b6a52006c79b8d 0x547682d1d6b60d823a 0xfa469a30c605ab623011544067919b8d0361810b238 0x201045cd92d6 0x2010b608bc61 0x402075ad8 0xa60543e8df05e3ad6cad6 0xa88444445074010) (l 0xa87d1be21026ad9444451c6010 0x4cc3ad6c90e71ce30da2d4 0x3e8b54ccee0268eb228439c61b4056848fc2be 0x3b8554210874614766295ea38 0xa87d108b65111148c0a98d9810 0x3eb027703b4938eb5b2b5c8a10e71a8e8d9b8f 0x14c0a87d16a55ce288e1be0b44204d1d6b656b914 0x8d0645b2aecc1aa4) (l 0x1008 0xf22d0a511927 0x23d01e458da927 0x98c20d55d23304ce053aa72 0x37a30b8f00e06c0785322c88dc41da3b04485e927 0xed5828ec931a5 0x241a91604c511c42ce 0x23082621f0a1671de) (l 0x246f2d88c2b588d38f10806c07853 0x48de8c2b59c780f0c849c91abf 0x246f4615ace3c4200f3d6190f7926 0x123791ec615ace3c4200f0a4190b8112 0x37a30b8f0da86c028fb 0x43796c4615ac469c7884 0x10de1d68f630ad6442e3c42864 0x43ad6c4615ac885c78850c668c32835))
(n (l 0x48de1d71856b22171e214d1035 0x6f0eb8c2b58d206d718b38078ec 0x6f4615ac18436ace01e31c0d8fa 0x86f0eb5ac0b5c723b472e308b1a3 0x121f0d00d48b19e0ca6c1c4084 0x437875ad88c2b588d114 0x246f46171e1b50d8fd 0x10de1d6b6230ad6) (l 0xd1b8e349111abad0 0x12d73bc6901301e2969889fa1f 0x12d88c2b5cd1884 0x10de1d6b62309a3 0x2d73446783186531e03d1c916 0x246f2d85ae6884700703663c07b8e 0x86f2d88c2b5cd1084 0x1951c88e01e20910027) (l 0x6f46106a3383498e716a048b807 0x11851323906a7789314a57a0806298f 0x93442885a006 0x28c2b5cd119e0c68e5188352ba8849314a424b555e868 0x10eb8c2b5cd119e0c619442b8e4728c5c603504e20caea21 0x10de1d6b61c7035 0x21bcb616b9a271c01c1308e 0x10de1d6b61c7221) (l 0x4b5d1983044009845868 0x96b9a410a8e51986d44020847b8a 0x437a30ad70cae391ca310da574470fd 0xde8c2e3d0d06d 0x1318442b8f4408581a882 0x8c2afdc7a203dc8e4c618f 0x21bc3ad6c461 0x48de368448881de3b43280780757c8791d827) (l 0x10de1d6b616b9a3 0x21d6b62302d734467831a21 0x75b8f44020842916 0x11815f88219c215a02bc 0x10de1d6b616b882 0x4863054a515a821 0x91bcb62302d74401a5092946840d4fe98e 0x48de1d6b62302d757e8804180f) (l 0x123adc7a220ca88042835472081c6abd 0x21bc3ad6c2d7 0x3ad8138d57c438da297 0x2475a3d8c003d108350c8a555f02b3de88c8614b 0x2475ad88c0b58079a34420d43229571a0ad68222 0x13181c78351daa54f11df 0x25b03b43192671aaf9c582600a778db297 0x1180c18ed300e354ab6a) (l 0x1180d186d 0xe3d6b19e06a4595e826 0x21b60c81338b57a22c7d968 0x21bc3ad6c082 0x1d6b584180f 0x120d5c68c522cb051d99f 0x21bc3ad6c1a3 0x437875ad8) (l 0x24eee0da2bf6ea6762f924 0x4ad901f1841a8ed5820acd194300e19108a66770888b82bf 0x4835422495c5371 0x48de1d6b6407c615ae0d5c602b23050c03862 0xd4c18072e07c4131ee59b109bac5f 0xde01e1a063210 0x123ad6c80f8c2b5c1aac105668ca18074225c15f864 0xb641a8ed30601d0897057f108131263dc601669a5))
(n (l 0x3ad6c80f718b5089064 0x23082b306529baaa55761902fc5f 0x13116288dce2fc38 0x4ad906a6891d82621e8488b126470511b9a11 0x2d914406dc602b3448ec1310f22c511baa62 0x91bc3ad6c835582e38349a5 0xb6434a3b6e25a09345f 0x5b5b203e30ad706a0ac8d1f124eee003b8f) (l 0xeb5b203c7682b04e5d119213 0x241aa110c649d602d5 0x12b5c1a8ed46c19493213 0x5b3184769b25483f51a211 0x246f4613643f4039ad 0x48de1d6b6407c615ae0d5c6868 0x4615ae1a509211 0x86f0eb1051856b835) (l 0x2105185c61a031ae2d5201a 0xb6630ad70dae3034a11 0x5b21b41338c0d2849b89a3 0x3796c8d00da0987d80a6e28ecc045f 0x21bc3ac41461 0xeb8c099215b8a 0x86f0eb1040d43438c 0x141bc03dc7ad4464605ab3892cc4300b9b0) (l 0x48de5b203c1a9f177049d6a38f4646055d44571201c108178b86d215912 0x123796c80f5ae0d4159f10c85c1532d471eae9b8c456aae25a0c2b00e0840b912 0xb641591688ad55a0913 0x256c8353e21914a9272e0459c798188ae2487063 0x134452d3171b4afe 0x48de5b31816b8351da60c132d4 0x2d918e5a5c7916 0x48de5b31801ab8d5aa830131a3) (l 0x12b641a8c704c8ed5538f 0x91bcb66302d706a1a4c6826 0x10de5b203e3006d 0x91bcb66300355ac3b51b026 0x437875882 0x37875ad91060d426c6044c0241038f 0x48eb5b220c1a84d8c00ac101cb5a6b2d091a3 0x4b641a82b04072c62ad35966d0a52a5334e2429b8b) (l 0x10de1d60d630226 0x16ca27 0x1237875ad91060d630b8f 0x12214671b21fab551e1fb 0x48de1d6b644183509b184341a3 0x16c88310a135c702b344459b9ad2 0x503083519c0b630820476678931b3318af5c4238 0x4a2606b184d123b6e6b4cd09124428c0469fd) (l 0x8c2af8d494a 0x75ad910a18c474615546895e916 0x437875835 0x437875c60 0xde5b21b630b8f 0x246f06d8c26b4038fd 0x8c2af8d694a 0x246f0eb1061b6309a3) (l 0x1bc20c36b8c5761a8c7a9e 0x91bc20c36c61476e315db710d42387ea38 0x86f0eb 0x48de8c060c1a88e5b28d96a026 0x488552e0c41aad9056e3cda9746047ed10927 0x48de8c00350898306a2396c869 0x1260c1aa3771a46832117 0x122141ab8d22c8e56098d))
(n (l 0x437a30082 0x34a7e96a8ed3fae3e2e302 0x378fd2d536a7f61fc52 0x34a7e96a8ed36a7f58138f 0x4c60306694328203f4b5476b421fafd9ad38f 0x10de8c00d5c686834619486a12 0x754605b20d41386504084c9311671e8d910a96 0x98c00d432a1324c8d94b8ed) (l 0x4ad906a080c7a3d426234ba38f 0x98c0b641ab8b0408e11e8ec 0x26302d906a1914a9f136a49dc7863 0x131816c84d0f82ed099b571e085530ed 0x14b5b28ec76b8f 0x114b5b20d4a282b3968ecc60ed712081c58c55a6b2c93116 0x123787546006a09c34a3671e8f11a126 0x10de8c0b641ab8d) (l 0x2bf6ba694930ed 0x98c00d55e9914c50ad4088d 0x2d911caf4932a6 0x437a302d9 0x23d21ab010f9de 0x251e835306434daac06e4a04c0387 0x263023d06a1345da3a52e235531b5 0x98c08f5c783509a0ac5db8d24c6762298b52e2351b935582484919b3) (l 0x13181c783509a60c158bb71aa551b917 0x906a6445eabe47688d1ca9711a4d4feb89 0x10ea8c020d6c0353461a1c6926 0x11e83524e18c039b5 0x48de1d4b601a8bd0c6674da2d65a10fdc3a36 0x91bc8f41a82b17649c3199d036e251b916 0x246f0ea8c0b601a82717a6943199d1da6d07ba36 0x98c08f5c783571a789813b8368a551d1b1) (l 0x98c0b601a84d3060ac5db8d0426d14aa3a 0x87546006a68c5d95d57aad4f11da22c0816b1a4 0xde1d41a4da38d33a49c5e916 0x21bd1801a9a3 0xafc76b8d44684e21a26 0xde1d51815f98c1dae349318f50288d09a96 0x21bd1801ab8d 0x1181539e3) (l 0x437a30035 0x11d227 0x11e227 0x11e142 0x5d142 0x160142 0xce942 0x5e142) (l 0x1ae142 0xa10b8 0x209142 0x118609389 0x16038c 0xb651dac0 0x214c6940 0x1602bf) (l 0x2212c0 0x155ac0 0xa52c0 0x15f2ab 0xa00b2 0x63144 0xd21b7 0x11e374))
(n (l 0xa523c 0x11e2d8 0x11e42a 0x11e23b 0xcf944 0xb5609445 0xa5412 0xa51a5) (l 0xa50e8 0xe3d6ab5c 0xa535c 0x22e35c 0x7514a 0x11e144 0x160144 0xdc60945f) (l 0x9f0ae 0x21bd18093068 0x1252c2938b57a69047827 0x86f460 0x3aa308ed71e6cd09ad9 0x4c6106a3b5c6aba46e5d031a97 0x91d51843e03534a6d615296 0x91d51849307c06a3b5c6b8f) (l 0x247546124c1a01a8ed71ae38d1a22 0x86f1260d00d476b8d 0x43789306806a3b4d1b8f 0x43789306806a3b4d19a4 0x2c147843551a62 0x11841aac13066d51e18000e7f486b6f 0x1d4845b7212 0x1bc3a8930ed4766311ead971463cfea12) (l 0x123787546124c0d476a3b6b6194c623d5760815ead9 0x35b0ca6307498f426e1222262 0x10de24c1a01a8ed 0x4c6106aa0d4882011ae3d682d9 0x12216308355070a8c6b87 0x2630835506235c6ac1 0x86f1260d00d41038f 0x98c20ac26835666b64dab8d4162ed52a22) (l 0x216308354ea899ba97010488c03a63 0x98c20b41aa1311ae3221083414b4cc6b83 0x23846c425a663e2fa62 0x483511a4595da366e717d319fd 0x483511add55d97046d17d319fd 0x131841584d06a84d9998371cb655d8bb33a48491b83 0x48ea8c24681584d06a84d9998311ae391d1b447aaec5d883300205b998d 0x131841584d06a2351d1b4176af553b83) (l 0x3e08e11ab651d135176af5c5262 0x11841a98300ed5cdaa63 0x106811c514d288d71c7791ea31714988aeb5b 0x10de24c1a01a820 0x48858c20d54182100eb644138f 0x10de24c1a01aad9 0x21bc49834035 0x21bc4983438f) (l 0x20d0b641308f41a5c9c32b8 0x91bc3aa309260d41b5112d92ba238128ed 0x437893068 0x25672c852e0d4dd0ed 0x4a23368288ce806 0x48ea8c249834b8f 0x754610d23b4ba1b5 0x1318434a221d85b5578a206a82d409b5))
(n (l 0x48a246c82d5d806 0xde8c21a4369b5 0x123787546124c1a407ad9 0x482a46251506021 0x246f0ea8c24983480f 0x4378932d9 0x86f126 0x754611dae3d6ca11) (l 0xde8c249dc7a10 0x247546171e0d511082 0x37a30a207ece251bb8d 0x8c249c76a3d234a5d5cb8d 0x21bc1a076b8f 0x8c2e3908b89 0x4611dae354bac1 0x86f0681da8883638d) (l 0x247507c71c8881a86554c86879ad4709110c7ad8 0x24750ed06ae3108b31306b6431917 0x98c20ac26b8e06ae305d9832466cd09a3d2426751b333 0x924e0d5609b5 0x91bc3a876b8e19c8407e820548fd8afad8 0x1bd184670205a6fd940b89 0xea1dadc5533f67f8aed1c45f 0x4378340ed) (l 0x21d41a076296 0x21bc1a11138f 0x43783438e06a09d0982566660d6c865 0x2630a9706acccc1ad90c818c46917 0x46124e9d41a88e474dcd6c86311a45803a39 0x1318415b8e426b44c1ad90421885eb8d 0x21bc1a11106c 0x10de0d08887e23b) (l 0x21bc1a111213 0x21d41a076212 0x98c249c762834461b1c7820 0x1221630a8306b0a099b87 0x86f068 0x246f0ea8c249c34a221da0d413b8f 0x123787546124e1a5110ed0d809d09ad8 0x48de1d5184938694443b41ab8f) (l 0x48de1d51849386944423836a11 0x4379110ed 0x4c610d28887606c 0x91bc3aa309270d288836a13 0x10de 0x28c2e3d08ad7 0x81abfd 0x206a8f4d1863) (l 0x40ae308351d6b60da23a 0xa30a220d8e3d1d863 0xa3083571e8f0ef063 0x10688c28883638f 0x103306ae396c020 0x815ad74628408b15d 0x10688c2888362d8 0x339c72d5342214d1292) (l 0x6fc610c63edfb0f3474604418af7105c15fb8b 0x28c20d5c70631f63cd6aa3a 0x20571841983571cb5d6c820 0x37c15c612e8370d9913 0x49e30bb8366af969b89 0x8e5b24695eaa4 0x37d6cbb83188c1b8b74 0x518436a3d42252d4b23a))
(n (l 0x5185130cf00e20dc7a3d436af0d20fd 0x14614441b402b8f 0x4706d472b55c429e 0x14614441b402ad8 0x91106d00ae396ca11 0x17c610da0144188571cb656a9a157c3ec79b89 0x14610da015c72d95aa685c691b 0x2f8c21b40288310ae396cad5342af9c48fb) (l 0x28c21b402b8e4208e9c6b89 0x17c6119e20d6a9a171a3ecfdac1 0x46119e685c6389 0xa3086d4208e9c61ac 0xa3086d00ab651db89 0x17c61106b655c8fb1e67ecb8b8b 0x1b56ca3b7108e0fd29e 0x28c21b56ca3b7103ec7991b) (l 0x420d6cad5340dd22018d 0x8c21b56ca3b7103ecfd38b 0x41a230a22 0x24428f467a2643601dc7b880b220cd2294 0x834461 0xdf368695811121b820807b89 0x10685b08881aa3a 0x41a16c0e9106b51108216046894a2d7) (l 0x51811106c4228d40211b 0x8342d84441b041a11 0x8c03391d88310a8408da1a71a83ccc18d 0x11816c0ce2be841a038c 0x8c020c42a10440fd87b97071ab5907c5f 0x51816c2261440d51d8832be841c491b 0x20560d4419a2582e355f98d 0x10685b088836083) (l 0x516c0eb68c8408b45a 0x6f86d00ab5d10211 0x41a16c222 0x20d0b601a883 0x8342d8 0x2300ce10a6c9c4b5c 0x41a036083 0x41a036117) (l 0xe2c679a200aafc2ba3a 0x98c0e2c36a3810aa4d1d8fd 0x1068 0x41b16c23a 0x41b16c461 0x20d8b608b91b 0x9c791a57e631b9a11 0x8362d8) (l 0x836461 0x836117 0x106c 0x96c461 0x12d8 0xa30b8f 0x51851d11b 0x51851d1a3) (l 0xa30a3a 0xa308dc 0xa3098d 0x2 0x671851eb8f34a68c8ba2003416c42ace6e0a05c4005 0x6c8c2b611d11b 0x11851ea3a22c37960389 0xd91856c38d57402560297)))
open T8 in private def ml3 : T8 := (n
(n (l 0x11e94b012778739b5 0x364615b08e9c6809 0x46171aae829a912e08dc178c5 0x34a6748d18f024458351b2 0x11e94b2860208b3880c478960014 0x364615b08e9c6805 0x364615b08e9c6917 0x8e8c28f51d1a5234e348b389) (l 0x8e8c2b60d29a333b17c8d38d5740108b1b2 0x1184c7a838540bc45b87 0x8c28f4a191a71aae8ba0bd52e8dc108ed 0x11e94b710b000a885 0x8c28f5c6a755800541796e2288cdab127 0x6c8c2b611d38d 0x4746171e469419151d88443082f 0x8c2e3c91a97422a542886b) (l 0x6c8c2b611d117 0x8e8c2e3cf89de11a89111867 0x3646171e9d4760ea422a540a805 0x4746171e4693aa831d8844f102f0c87bc93861 0x230b8f66620cf13b824e06c8527f 0xd9185c7ad434a68cce91a7106d88b1b2 0x230b8f22ca943082f1bc3a911927 0x1ac6171e4bdc50663b048841809) (l 0x695c60eb0c6b2139064 0x6b1856c38f34a675682c1710458d98141da1847506a 0x6c8c28f5c799d3e2b05c42d60283b4300ea 0x6c8c28f5c799d3e2b053aa8322ca956b014422a5476061 0x1b230b8f33aa0c0a0ec57688c301b4 0x5b08e9608151da3ac8582f 0x230a3d71e675682c122ca956b0151bc3a94ba1152a01028861 0xd91856c23a) (l 0x8abfd 0x6b1851d86171e45dc6c29 0x358c28edc486171e45cd938d 0x36461712185c791510a09dc602f 0xd442ad47181acd0218 0xd91856c014712185c7917 0xd91856c014712185c7b8d 0x23086171e3710c0df) (l 0x6c8c2051c4b8e7188e518917 0x344025da3fd 0x1b2308ed028e2c30a394626888b220 0xd9184768147161851ca3142068888114 0x358c28ec0a01b1bf0a56a117 0x364615b03b40a389 0x1ac6147a8edc438f0c245cd938d 0x6c526e3d078cf) (l 0x1b230ad8710e3c309150a6215c6220 0xd91856c0ed028e3c30917 0x1ac6147a8ec76814710e3c8b38d 0x6c8c2b600a38871e459c6220 0x3b5682d617a0688a1dc24caf410a26 0x11ce215e91424c068a52ce 0x1b230ad8028b5030117 0x47618108a20) (l 0x8ec8a9a3 0x22ad654e82f 0xd91848b9f16e303c35aa7 0x61440b5c6fa11 0xd918476b8871c8dd1ca310c245c4295f04e048d1220 0xd91851d8ed028e21c72374728c430917 0x94c46d16ba23 0x3b5c723122c2f44295f3461981682f034b5cd219c31863c10a0d00c88dc5262))
(n (l 0x230b8e4621844295f05a378d2062 0x1184332a51b06301288b1d6a049338b 0x28a30a394624584295f344b5cc7915 0x1dadd1ada118889987545d 0x514611da8c48b15f5ae639ac915 0x76b8e5ae84493067 0x6c8c28ec76814710e39c6237472dd118861 0x23081b54aa5c73b8b) (l 0x6c8c2b6076814 0x46102a57c8aa0f712afd0a06a 0xd630a3b02ae3c3095f22e6c889b89 0x15344b510c0de 0x11851d8150c24596b389 0x364614763b40ab8f22cb59c4115 0x230a3d02a1856b2752285b875b8d 0xd857910917) (l 0x230a3b02ae3c302d7 0x6c8c23b40ab8e4728c48ab89 0x6c8c23b48d38e46e8c4309a2710a74162aa31c04940a20 0x2388d23922ae206f82f 0xd91851d8ed02ae391ba394621856b915 0x1a405e68daba61 0x230815348e391cb740c05f88a2d7 0xd91856c0ed) (l 0x364615b0051c7861 0x11851ea9744606dc6927 0x364615b0051c79dd 0x6c8c2b600a38f 0x35446b5cda009 0xd198305ed5cce261 0x11c69511b743b8e2845b5988867130135 0x358c21a03338a27e2ec98009) (l 0x364615b005045ad7 0x6c8c2b600a08b 0x18305e6d5aba61 0x1b230ad8 0x1ac615b20bd6b9dd 0xd630ad91da18417b8f82668c93915 0xd630ad91da18417b8f44104cd1927 0xd40a23c8263ac73926) (l 0x1ac615b23b40a23a0c20bd6bb8f 0x5b2e38d9b311d4a5cda2d0 0x1ac615b2694c79b30c81d9088ea1066d1c6009 0x8c28e83082f71c888d9b311d4a94da2215a22f431213 0x2d936609c758094c46d119213 0x2309a536684404bb4574849b6ac1 0x1184768613466d47501b 0x769b54783a804a6203c4c482ac1) (l 0xd6308ed3060b49aa3c1d40685e90558260003213 0x6a4d4daa3c0cc20d60809 0x1ac610cce2841b8d2d44bc91009 0x118476ad771c68c931b518c080b8067 0x4611da0b4a59b5478989da2720ec068292c1 0x230a3a0c2690da01b 0x1184c18615821908a38d 0x11843082f582fd939b8d) (l 0x4615b206893009768a955bb8b 0xc2b511401b 0x1ac615b23b40a06105eb58d1927 0x1b2308ed0288e83082f 0x338c2214d58de5807ed6a9b2 0x358c2214d58255807ed6a9b2 0xd435885824e216aab0 0x4610d6691609a3))
(n (l 0xd9184358855aae348b9b3 0x6c8c23b42da3a0d604842927 0x4615b21ac6f38f 0x364611da0511d02e 0x6b1856c8ed0280bc3038f 0x358c23b51d06071c49c42809 0x1b366b051e443 0x6b1856c85b0c049c5e821366af8752c1) (l 0x510140c0498a1808 0x6c8c23b40a23a 0x6a68893809 0xd91851d82f10a1840d117 0x364611da05017927 0x474615b28ec3188522ce3075867 0x1b2308ed0280bc42809 0x8e8c2b651d8cc19c49842b8d) (l 0x3b51dad771c4983095f1d4e286d01b 0x23a30ad94760bc931ee0a657dc60ea 0xd91851d82f234184318850a6e307581b 0x144b640a23b05e3380418d 0x6c8c23b40a02f 0x364614761ac4298d 0xd918476814 0xb65c6b74) (l 0x8c2054178614787c56a1b4 0x8c20541786124e8f105b8b 0x8c205417861478b01089b4 0x11840a86071cb5547211 0x230ad902a0bc0d9274787c53ab8f 0x23c580845c71b4 0xa82f56c84505ad5 0x16c8ed02a0bd1c38c2428f62fad4) (l 0x8c2b64768154740bdc6061 0x7691a05ee3908915 0x16c80e0c84cc30126 0x6b1856c8ed02a14d1d02f 0x4615b21ad09211 0x364611da8e908127 0xd918476a3a 0x2a6896aa11) (l 0x4615b20551d82f 0xd9184768df 0x18ad902a8f4d0169 0x1b2308ed 0x364610280bdc6915 0x230ad934a051c698f5a84688b23d 0x6a6d493809 0x364610280bdc6927) (l 0x11d1856c8ec05eb5030b8f 0xd9185c69b55801849a852 0x6c8c205017b8d 0x2396c98347a45846867 0x1b23082f718184da052 0x6c8c28f429809 0x16cb3142260c17b8e57614c5e915 0xb659982f47adcd109b30982051c45f) (l 0x23a33e8f48b373870e09068c5 0x364610280bc309b4 0x6c8c2b04da809 0x11302f6ea88d1aa61 0x6c8c205017861 0xd91840a02f 0x1b230814 0x1b2309b4))
(n (l 0x472263068f160abb05e190099b10c206845a60 0x36461 0x1aad805e18509b730c860442915 0x1b16c02f0283b55d127034b01b9865 0x362d805e1850994b5aca59113730c8604f7885 0x1b16c02f028ae89381a424b05b9865 0x362d819c0515e2b6440afc41340 0x16c1ac43409cb28fc) (l 0x1bc1951d981 0x38d1bc8ed11867 0x3536805111ad622c3ac33373 0x3791d9de0a409ccf2be 0x361b40b6e35680de0ca8edc4a2322cdca2f809 0x1b405ee3560a2322c14c4298d 0x3531e069b8227472e1c619dc 0xd8b60da02f0283b55d061) (l 0x16c38d57806c13a2288a694d9ac1 0xda211cedcd09c5f 0x23d0366cd60375 0x362d83680bc0a0ed5748894aa3a 0xb60c791a47621462220 0x6c71e0bc0a0ed57806c6122444c690d10084428e5b9876 0x6a49d11809 0x38d10a188d20de) (l 0x1b16c1b405e05076aba 0x355b0e3cda38d576888d298f0cc6cc41809 0x6c5b06d0178141dae351123a 0x1c7abb6e6a997f0630c888621911 0x6c5b06d0178141dae351101b 0x23876b8d034d188a18e 0x6c5b00bdc6abb6e6184428df 0x5e888298855ae4511088b687178fec45) (l 0x2d83680bdc6abb44614c5ea3a 0x1b16c1b405e05076b8d 0x1b16c02f1dae316b8532be86830a20 0x1181c782d57ead51da230a657c93b023c4180419a3 0x1181c78ed3e2a543081b 0x6c26a3b55eab55ac4580415f3b877931020 0x23002f1daaf55a9f15acb505e95f02418c0d10b0cc788ee1de3dc6301098f 0x362d83680bc0a0ed) (l 0x1181c782f52a8dcc1ad771a14c5e915 0x362d83680bc0a222 0x23029758288d5f1270102f62181b 0x6c5b06d017814 0xa8601b88ecce2be 0x4605b06d01781531a88c8523a 0x6c5b06d0178ed 0x1801b) (l 0x8d81b 0x18181b 0xd9e3 0x13381b 0xdbb9 0xd975 0x1980d861 0x10809) (l 0xd48b809 0xd57f809 0xd531809 0xd4049df 0xd404971 0xd404bb5 0x6a024d1347 0x19804853))
(n (l 0xbd30b83 0x1682a 0x24a08b5 0xbd1a96f 0x60af00719f34a1a8d90f8 0xbd5c96f 0xbe0596f 0x6d49084d) (l 0x49c0d861 0x1380f 0x5140d8c3 0xbd679dd 0x6cd890b 0x33077 0x25818077 0x247ea1b) (l 0x247ea9f 0x247e9ad 0x24880fd 0x247eb3b 0x247ebf1 0x1643300f 0x134bd96a 0xbe29afd) (l 0xbceeb6b 0xbcb7b55 0x24b5157 0x24d3157 0x1174a8b4d 0x6cd3165 0x6cb5165 0x250a1c5) (l 0xb64a8a2d 0xe34a8ab1 0xbc8ab41 0xe2c7ba9d 0xdcc7ba19 0xb5c7ba19 0xd74d58f7 0xb04d58f7) (l 0x4848804d 0x6c8810b 0xbc8abf7 0x1185bda43 0x116c7bb39 0xe3cdfac7 0x6fe2fb63 0x178cd) (l 0xbcd9915 0xbd10915 0xbd52915 0xbcd316f 0xbcb7952 0x1800f 0xbcee9c0 0xbc8a8f8) (l 0xd8b60da02f 0x90b223cd118f 0x37a30809470e2d5e8fd 0x17c61716af47e189 0x17ad91bd185c5abd 0xbd6c8de8c2e309308f 0x17ad91bd185c6126 0x5eb6432c61))
(n (l 0x5eb643286d 0x5b22381011624c6c969aa6 0x16c8de8c00d447009222499c59a2 0x11804702022cbf8b8111434ce89338f36a8d063123 0x8c0238101162224995338e 0x5b21963003511c09c7e809 0xe3ca52d3 0x2d971e8f4fd347) (l 0x5eb644708531ee3d1e9163f4e1c0d19e 0x5b2239c796e234e1c0d340 0x17ad911c214c7b8f47a4988b1fa102e1d5f01a 0x17ad90ca18442b8f47a8815e126 0x17ad90ca09c42b8f2e8600b7127 0x5eb64328271faa99c7a3d 0x1c781a36a3a8d29fa2dc7f581234 0x2f11ca98c781a24c6d4d29ff2dce25052d3) (l 0x2f11c14c9aa36034498da9141d4695109fa2dc601c4ad2 0x5eb641380854ce3ca5a36034e1c4192636a450d2a21 0x1c788e0344991e1fa34a3a8b723426a601c4a0a 0x5ee3c4701a24c8f0fd1a51d45ba30220 0x1131b51d88d9c78355a663c33009 0x1bcb65c786d 0x344991e16e3e23b11a38f 0x14336ab5c474605aa3b11b01a) (l 0x1264780d6302d5576e140706a0cc20d3001b 0x4781b00d180416b555da60 0x3606b0a22f48d2b158ea5d47917 0x2301152461445eab152ea3c8b2be 0x23835aa60c6a5c8b2bf 0xd81ad4b917 0x6c0d64580f2bf 0xd81ac8b005) (l 0x1180359160a22f55f297 0xea6b4b4a2e212 0xd81ac8b2c0 0x4600d6468c62bf1dadcd4b213 0xd81ac0218c476a51c2b8e 0x1b035916 0xd81ad6c38c 0x548e34c7abd) (l 0x1b035a195782151d91b 0x6c0d6b610c98e 0x3606b5b0864428f7 0x3606b5b08644291b 0x3351300602445dc7b8d432634672bf 0x583d95f1a2 0xd81ad6c219 0x1b035ad8) (l 0x1b035884 0x6c0d6e348d005 0x8c0335c488534468467338 0x33442a1271e33969444 0x1b035b8d42415cd538f 0x3606b71a8488d1aa 0x11ca5169824 0x6c0d6e348db8e) (l 0x3606b42446dc7ad5 0xd81adc6a18 0xd81adc691b 0x3606b 0x2301cd6843dc309805970ac108df 0x8c0a91a000839a2147b8615b2a78c7b8c 0x1b08da95 0x3611b))
(n (l 0x6c71c37d1d861 0x3638e1be0211d885 0x1b1c70df 0x4604749885eb8a 0x6f23a22849ccfa6210a021532bf 0x6f11422c63c938d810a7e804053246b05c68eb 0x1b1c723a22863c93885 0x1b1c711824e19042009) (l 0x3638e3464511c127 0x3638e24caf8a5815 0x6c71c60c8b18f24caf8a5864 0xd8e39ba91431e498768eb856e24332a6 0xd88e8c7abf0ccaf553809 0x6f06618420c408eb 0x1b1c712657e1995da664c0228071a5 0x6c71c68c8a238) (l 0x1b1c72a75761993018001c069c5809 0x1b1c71a3 0x1b1c7115 0x1b1c7008 0x3638e 0x1b1c5009 0x3638a 0xd8184d20ea) (l 0xd8214758271bc14dc494b 0xd809c6f0537128f56c917 0xd83783394a 0xd83b4428eb04e3782994b 0x1b0309a410a18cee021 0x6c47a2348b2d9 0xd8184d2085 0x6a231baa1247849c8a181423115ae863) (l 0xbc30ad988a5b9b69ef 0xd8184d21b4 0xbc308eb36ab65c4864 0x6c0c26916823d 0x38f36a52d6c8e77120257f17076860106866 0xd8184d2445 0x1b0309a4 0x1b0daad8034788ee1de2860205e8ec) (l 0x361a536ab609301a3c4770ef3024cc50c0a008 0x1b0d29b55b0068ee1de4cc7a8a1809 0x6c0c26d56c2d1 0x3611447ab580d2d0580770c0015 0x8e34a6d51ead03bc6000a084 0x6c36ab600d1fd88650cf11dc3bc9980a0ec 0xd8184daad8 0x1b0309146d48d168015) (l 0x6c0c26d40436a 0x1b0309b54683a9c481b 0x1b030ad95a08d493015 0x1b0309b501048968388 0x361a536ab65693892dc8849301a17a214c017c 0x1b0309b5010b41c4a35 0xbc308de5a0e251a064 0x6c34a6d56c808244e2432c4510a09c0d16f) (l 0x3606136a020912d0 0x3606136a02091234 0xd8184da808 0x1b0309b5 0x36061 0x1b0da0ed 0x361b4 0x3608357a6ddb69fb))
(n (l 0x1b11e8ec 0x1b11e883 0x3623d 0x36026 0x1b0f7082 0x361ee 0x36009 0x36126) (l 0x36235 0x6c 0xce 0xda 0x31 0x35 0x227 0x2ab) (l 0x347 0x3fd 0x140 0x116 0x122 0xf 0x1b 0x58) (l 0x60 0x62 0x6896c8fc 0x230388 0x11807ea9f 0x2302d9 0x460 0x3f54fb8f) (l 0xfd2d2a7c6eac1 0x3f54fac0 0x1faa7cd69a3 0x3f4b4a9f 0x3f54f1ad 0x1faa791c08f 0x3f4b4ad9 0x7e969) (l 0xb60470b47e0a790938e 0x3f56c064 0x3f46f38f 0x7ead8 0x7e809 0xfd 0x6b 0xdf) (l 0xdd 0x53 0x2e 0x8 0x1a3 0x1a5 0x35a 0x2d9) (l 0x64 0x38e 0x21a 0x2d7 0x2cf 0x389 0x1c1 0x1dd)))
open T8 in private def ml4 : T8 := (n
(n (l 0 0 0 0 0 0 0 0) z z z z z z z)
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
  if b1 == 0 then br.read t 8
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 9; (256 + x, br)
    else let (x, br) := br.read t 11; (768 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 9; (512 + x, br)
    else let (x, br) := br.read t 10; (1024 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 6
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 8; (192 + x, br)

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
(n (l 0x5ecaf657b2ad956cab653b29d94ee2f715b89dc46e1f70db85dc26e0f69bb4cda66d2f697b28d946ca364fb27da56d2b705b81da4ec9b64db26d92ec9764bb48da46d1f68fb46da36e03649b24d926dff6fdb7ddbe6d1768bb44da26def6f5b79dbc6ddf6edb75dba6dcf6e5b43da16d0b6e3b70db7ec8f647b23db76db76d9b 0x460d17f45ed17745cd16f45ad167458d15f456d157454d14f452d147450d13f44ed13744cd12f44ad127448d11f446d117444d10f442d107440d0ff43ed0f743cd0ef43ad0e7438d0df436d0d7434d0cf432d0c7430d0bf42ed0b742cd0af42ad0a7428d09f426d097424d08f422d087420d07f41ed07741cd06f41ad1bb8cd9 0xd28b4a1d28349fd27b49dd27349bd26b499d263497d25b495d253493d24b491d24348fd23b48dc0520420320229db0094ed800c8cd22f48ad227488d21f486d217484d20f482d207480d1ff47ed1f747cd1ef47ad1e7478d1df476d1d7474d1cf472d1c7470d1bf46ed1b746cd1af46ad1a7468d19f466d197464d18f462d187 0xa7369cba7269c7a7169c3a7069bfa6f69bba6e69b7a6d69b3a6c69afa6b69aba6a69a7a6969a3a68699fa67699ba666997a656993a64698fa63698ba626987a6161d1983872660697fa5f697ba5e6977a5d6973a5c696fa5b696ba5a6967a596963a58695fa57695ba56695780440253f60032ab4a9d2a34a7d29b4a5d2934a3 0x9363d9a4ba926a47a916a43a906a3fa8f6a3ba8e6a3792868d6379a33a8c6a2fa8b6a2ba8a6a27a896a23a886a1fa876a1ba866a17a856a13a846a0fa836a0ba826a07a816a03a8069ffa7f69fba7e63b19f7a7d69f38e467c62699efa7b69eba7a69e7a7969e3a7862319dfa7762199dba7669d78c467563119d38c267469cf 0xbab66ad7ab56ad3ab46acfab36acbab26ac7ab16ac3ab06abfaaf6abbaae6ab7aad6ab3aac6aafaab6aabaaa6aa7aa96aa3aa86a9faa76a9baa66a97aa56a93aa46a8faa36a8baa26a87aa16a83aa06a7fa9f6a7ba9e6a77a9d6a73a9c6469a6fa9b6a6ba9a6a67a996561a63a986a5fa976a5ba966a57a9563f9a53a946a4fa 0xb5bad66b57ad56b53ad46b4fad36b4bad268c9b47a306d168f1b43a3a6d06b3fa286cf68d1b3bace68c1b37acd6b33acc6b2facb6b2baca6b27ac96b23ac86b1fac76829b1ba0a6c66b17ac56b13ac46b0fac36b0bac26b07ac16b03ac06affabf6afbabe6af7abd6af3abc6aef9de6bb6aebaba6ae7ab96ae3ab86adfab76ad 0xafb6bebafa6be7af96be3af86bdfaf76bdbaf66bd7af56bd3af46bcfaf36bcbaf26bc7af16bc3af06bbfaef6bbbaee6bb7aed6bb3aec6bafaeb6babaea6ba7ae96ba3ae86b9fae76b9bae66b97ae56b93ae46b8fae36b8bae26b87ae16b83ae06b7fadf6b7bade6b77add6b73adc6b6fadb6b6bada6b67ad96b63ad86b5fad76) (l 0x57b156c53b146cf9c4fb136c4bb387126ce1c47b116c43b327106c3fb0f6ca9c3bb0e6c91c37b0d6c89c33b2270c6c2fb1a70b6c71c2bb0a6c51c27b147096c23b107086c41c1fb0a7076c31c1bb067066c19c17b056c13b046c0fb036c0bafa7026c07b016bd1c03b006bffaff6bb1bfbafe6b99bf7afd6b91bf3ae06fc6bef 0xd2efaa6937d5347bea1a2df4cd0ee837cc33fbe619edea8a86d4373bbe519cde9885ee6f7c6335be2999df10cc6f8665f7c532dbce995de70ca6e4f725be0107de47799321bcd1069e3f7b931dbdd1c7fb6c71f6da1c7bb6671e6c77b6471d6d91c73b1c6d81c6fb1b6d71c6bb1a6c67b196d51c63b186c5fb176c5bb166d21c 0xb1a51f49019e69ef988f93451422991430bdb2bf2f93e821532e32b37338b23b5312e3cdccee5320335c8117a222d909279177dce44df6390f7d4e42df439077cce40df23ed3ec3eb3ea3ef3ee3ee3c93c83c73c63e73e63c23e43e33bf3e13bd3df35bbed9acdf6cd5efb46ab7db353bed1a8dd3efa65477d22a3be89a6df58 0xac48e974e0012198c84ca73071e4d4ad03864ef5024d40decdf48d8fbcf4c999446b351f28797b47b67aa4045a2fc2408bff20153b3b1e62480050489a5c8778964a695989212ae8d9a2a25dda081b595721f1bd3d4a5156aa59dd224add8a0905cae7ce23ea3e03114f83c9800a1566ada364c72a3e219598b3f9e31ee1c490 0xd91b670e00c556e56f94f4d44f90869e253932007800c00bf09b5482a215e71ef19315d5b3662ab72a786a05736e23b5886ef19ea180fd4f810e9b81bc9be1db2a66aa55ca28810e5ebea17cba89121eb1a79019ed4445e89ab0a57a1fa8e4a18f30f70e50445021ce10cdab511d0a8f03c9219b02198b421e5910ccebba4704 0x7cb027d247afe6560b543d720022737b243b598a0d6fd67c9dade9243737175cbf4b79a9b1d7e47e6490b9524a37f26e5212f64f9480dfd42912023272922bd244ffcf50f5ca79620d0cd07bc478406ae37a50846032b75112f84a24818b45f3cf7c82140ab9d3bf4d568355737a540e47c1a7b20dc448476f340dc4b9d5caea 0xbd408dc0f015f8a96f2463abf7e8ecba22002bb75f8dccda4ce5952fec3443297ec496a2324d3822834bb3550e848f588cdf5243f378ec2835542bb30f5e8488ccbaf020954b4ce7eb8049ddcba52aa895416a033c412a3d728a55ca9157c85184125a2fa47c47b4410a7731317ce590801a990a2ac92917495d7887e029119b 0x794d1dea9698b241223a0592c10cd99908ca68c452e7dbd408b4b4b6593488dc2278bd589000810b75004a38af5412ae339e56c3472a3cf54ec6af442200fa5c808961578a485142f90f94f7c830b45f748397d6416acc5ab9ba97eb17aba18315db94b7c050332d22f56244435fcddcdc48f8e067d10cb5fb9262890938e0c8) (l 0x7d248857aabe548907168beb9f3906ad7c823d5922a74c9286e2de450501902196989aa22e67f2643d21d2996958225380a7afa244763cd6b7f79a23f2724ef4922ff0a74c49cb943d49286649a3e020c010af577680aa095019d4f62a74ca9142a8dc41462c88eb74a2283370a3a1120911d595f055688fae4332e8c4e53322 0xe12abad13b3888e0317894e1de297985189256adf25dd8b4a6857d2c16773428e94c1cee51e1402fc49f6900dd7ea2a59f11f7d60a5e53855e8cc93240ebdc2a65252203815faf9882d5c6f481d293c2e24ab5000d70ac5379480967e2a3dcbf0f54c07d33bb4702798a97cc6c3482f84a5156b7171179ce1ce9009ef93b2929 0x6a7fe22b38a20c2bd024a7082cc06556c0560a80ce012dc4b9d70d7493548e7c861043760955e9051f811f5e6453e618693d0e230114a108968b29916af68fa88416fa626889604395e9f2d346ae4124604eccf13ba914f88a48f60d27e82bd6bb20829d311e860020f2d160e58915c81263bd811698b04780c573a20ee6ad9a 0x4784a407ec400a302b4be388008c7ec3e728438f58bd6687d27dc7e462e977e227b587507fe786887e8f911984663090a6209cbdc2c69faf7c986a2e5f691ebe1a4515df887ec95b5862e8466df2227b507fe63e446784a20f01f1161a8b97da47acd9f0a282ca70927614c861890ed712835bf5aa2d01dadfd29c2af4002437 0xa934814c496820c112c532562ae5a42103103e630c2a129b5cf9c9fb2a48ae3c1812ec9d8efe572001429002f948864b3eb2b5bd95f98b75cf0c98c88a7154a7b39fc118af78fb8fc0d8c8d8d8480480cd9108fc0872f1d822833fe3e42bc32cd6a8e38a7c914d9376e1e33c252032429a5939d51592c99b25e58a88183229b5 0x58204ba7c56bfbd2c475e432a003c90a79573b1929af80fc0a11f672834484494457694801e782a02f4c457694890d7a0c6843918d5d2783461709490e51c097441e53e736929e117cbcf2f2de5310005804fe8ae653557222db286592883d3009fd1045c127022f80fc0cf8d88d8c863e033f23eb2afb8ec9e1ded3382bb53f 0x66c28a86cc0aa35393224b2c50d17e67e472a6233848e859f414f94ea831693672002b04a82b040872b9030b05693672097d95fa08c7652382843c86d85bf1b19117a26ac295eb8856488b688213bd34a46e6c87d0463f415193b7ac846e729ed2904db296e2245143916b51901125211fbce443f412425a241aae95418c2e12 0x6587da4f1ed21572ce93a93bfac897c65ef8d40aa592a8c9f4e59173800f9495081d9cd988048e8ea0f0d2f6c942bd71e2c5c504db6876440ea1db8a92a1fad9034a519cb02aac8bca4c42a153061b51bd0a31f5d96a5651b2fcc87142ea003cacfb0af563350aab5504bf42502082a250114f09cfd99d9cb35e5425786cabbc) (l 0xfea7e84c670011500e8d40aaf71f195a2c10a5209f1fc91ac79767c9e4da62bf32b92fbc78f187fd57654beb78c8a825327802319463785537d307ee22534652f9c78f093cbdf698ab967c9dfd6452d2dbb8bcfd4dacda8a4155d7f39250a833240ed26d07ec7e84a447d71e1d5166aa11470b4c23d2a45021f6918c02414404 0x496892df2cb91c904a8708b4e5ad9672fdd963096c4a111cbff599657d0b246f2fecad51259723920953cf974e432ecce5cafdc25b1e6c44742c91bcad512401f8d08a82574fcd85128d9a06cc558a60fea46e78216fafa10caad3f95b11bcad51247931e5cb14c18bc92809528198158a1532e55255aa147c6413e3f9fb1577 0x1e151be95856e9c0b8697b64c15eb8f16302826db83b620b50ed9a571519933d4b4bf820020b231bf58e940240641840c440a2a71911ccb64df425f418b548efa11097cb55c359777f49eee973664bff6f1338fb73b520a52519ca595fa918c732f91ca87d434b973302d96f4c0447301dc541955adc4ae1a1051980623995a8 0x82ede9dd9609936420ac03059505e61dbd3bb247751ca38895c3b279f660d97f6e971d42cb7d307483332144633a18fa89bd5a6ab4fef1459004cd09a5150042052102fd65f518c7ea2551028fbe0620820b2d45ff1fe9fd92c9089851eab9a969054072eec800804995b497f2664446a713bb5944208a831397b5c89897f058 0x5b360da26af4fa99cb8c210d6bf357fee47d799160c968007185c33d1b36400bff21324999c84947e73c4c2a05667534900946ae63cb25453f824a51ce65ad6e7970dca1cfac8a9104e0cd4ffcff0a18fa8940013c144b5134033f53ea209f2189400858e21723f51f1c2aaf460d6a7250cc9b3ba9b99b89b79cc5b8682ca82d 0x7e0829c31a80e1d76cb9f119c48ec4104b9c2e30bf056649895e81870f38502c8860b157a092800829446f582fb92e96a2e50ff492c9e1ccb5477d7c69a194d8374c04a015f810028548514827405d0a695359db101900990f1c51eb4e2dd6962b02453518b8595047f1a51a5e58ae247b7c0951c1546247b254fec84145ad62 0xcb2445b4402674dcc6162c916cb25101eacc1f170e43b20d6fd7ecc84ad8ac17e6406aeb53629b8a95e0421e246590d5e812eff1a895afd608324d8740bcf90aa5a11318447301fa91d5c46f009011002815430772524a175221d19332e44b5d72e40c7f46285998d20aa2f9fa158230c876421ce1e223d5800583e052ce67a7 0x4e5ce64e4caf1c7054e1fe923d82ebc52b83c94c1b7f0c610096725b360e72e26896816a3e7b7540ea0650229888689c0eeca51432a463a520826850311501cbf228e27b3098c4d42a7c8829d655c8423b138c23131098c2239ebc26b00d620fc13d7898a73fd918cc4001582053b73b2244c47e060c056b770c1ab6448988f) (l 0xcd6b10500871492414bf529122a215508bb140ca6f24a59f90da920e59195ff3c62b62c191ec26f12d6c491ac013967fc9352d8b0603364415463287fe60e68e509c4ef0a5556aa072819280551f1ff04a8332a710016f281d4364e4a1a5239d3104934a82972cff126a5a960c046c882a8007607ee445e250a83326cd035a28 0x2439c2932a6d5be1272401c024180ea424142612ab423655f722731310a80d208b410257004e6592991a06053512687e5cbf58008055beb43a090110510ea928efcea4830878821414a4c5362a615c2a0a3c82bcb540d049edc79b1e7d1e28449c5153904185c3822a440048e44ae2510389af316cdbea0756fa70280174357b 0x5f522758da840ca404cc11aa4122a120d9d369478a48f13579486090c8044b80110c13bb94a6e49e828070dea01faa80e0c04d4aa58c004102fc8abd400f23a98b459a2b8b0916769c8cdea93b4e5cb2dc07c61001b59742ec60f526aa6d582ad9890b655d2add7de4aa6f848050c42a9694a0732e4c9f3260c3d80a4c50101c 0x4d1c40c44840768ff885d581852641b04c1189a8a4100aa7f885d768a581814122d5440e0f8afd541a800ec657f1292bb94a3f015cafc0dc48514005dea6050c0f76452870d522952fa89ec0e040d539127bb72d4749cd4a2a875f62c03800804b154a3ef95c2fbcdc084d6384042216a1400f766138d8113cd4622a794a0a87 0xca01399b125cd33f0378ac0a604731451a9b497025a364099c8e5510283fafb0df0403794024f86699a31bcf80533dfbdcd4da48eac31b20be5109e3990982492e1485baa8d5e4b7125b2007dc8c51589ec0c51450088b54c6b012f62385802a78ff0ba6c0780c946bc5f19f9964a9dd4aaaf15ba10baa580e2887658010b292 0x66130f4544284000404c0cc454aa3357f13c283722804b45970f822a55ca80cf972575bb10cab0bdf20284c6e9ea2d039327c7026c2b1492916ea4633c28371ab458614b87b92b2800d818820d26a1411fd600a003b47dd2aa0381c448021a8a35003c80690c6f00a85d19002290002a3580936bc08ca9e5a909843d86f8201b 0x5710e810be984541371a2cb61284c8008c652506f052f106902131ae088957783e58167ec7825b844fef4dc4a104c110729b3110b264164d84982b11d29c15fea3e58493c0d46b2971032c07b054cc414420a845c0912294941bbd4184064c4a90514291d450ad1647524a90d6c3643511ad7ec42af458409824d6ca6e599eb2 0x195002cb5702e50e8084f35aa83170c7da4633c052a52506f45311089041522264b884133ae8cc7d02849b225ef9cd4002665ed15a2825688f588a0c7d30a1cb3532ae848a0c0a30ccb85dd7ef2e54645ec1592e809f3dd1829ee3ce5ba025750e80da14790c9141ee54e45d96897f73cd4dd2525e927875cac57e442b055900) (l 0x96ca0085b2647d1f226a41455b2a906858a1709c39152800ae573d0214d4843019292b4a3e9b9e804423ed9471d84e18201290c0f4e4fb629261a86116641e94800ae573d0217807b04363a8a0c27b008f001180c927c11e67df227d77c4a35967a52a55027c5160aaa3bfdb23f504b4c164c3176cafa609b95fc8e340ab215b 0x2b53f438b2083ed41e7236cc23f91265f12403351c0a6d780d4a89ce574a1158428348c6f953390b10cd48362c608b945339129a19ae829020534e4946192001b4200972bf9015642bf4dca500212c18ae068a1d026316a9a4583d712458a0b2b32f75329ef15c2a906a58b180c63041f2a0d211850808b2819402170ff4991d 0xb5399050582619cabc55b918fec71a460a083f54224230c103166abe8aa0308002acae21d000b990284c007f3202bc005b0c6ac2ebdc7c334f80ec6f8260c0488b0950118416a410bf154db00e96190fb507908cd6ad4ba481416198a2c5a91ad4817492e90c90bbfd05a93205cd23251e441a3945cfe13a290ad00571b0bf6 0xa143f92bc21d2022195f40197988109120cae2008bfa2002eb2403a4c71328bb49833d76075c4faa7e58eabd09216100f3d380b7490391903324c757b30024c3019200044a6a4f53c28300e03c79192814812e083fd4267f042304135148722c709c14225724637ea9ac868e68c801ad2b8103f826b4e73d24192b85a9421215 0x1929a5111e8cfbe072f5cf4d0c5f58b0ec6b5d34ca3bca14f54906ba02cc1747a0650257fe5dc410781ea113fb38de012aef2002235477d300b184208af45ea145010e203f8522ed0a8dce40079899477176183010292cd3828a0a4e1679ad6e013d3227f30ddd2308261025fc1d99402a05562ae5579296695539a86172446a 0xf402950dd8510779960951248410e8a01ada5c8512ac27b304f54a64b9d07ef35ecd5894e3f38f00a2325449211cfd1d762182043a6d287549ff570fc60ba45174a6bec10029073e255459b20b00c044a451248413885d8cbfe2983a960eaf75ea262bb1db0fd4962cffa70865c8703a5762f64ed88109e140e560a0e0aa732 0xe85e440841008fd6495ebf3aa4a48f8e18bec16239d0972832a79820255132bc4ef010106895d824ab3c8b954b760bb7acdf87d702d7549f1c5241183d69afb04007ae451e722ecba8c18a782b88a2c26504d10f04b64e0c2578a4bd66fc18bec16239d09728f3043aa642b3c05b812c10009582b65860e195ecb10c18ab0565 0x8a535ce01ea2957a90091499577da255456427f745479306f42080a3dda2e44032b94e8428514a9b7e79ba556b702a89ec102b887420500af70839245887c8302004614afa5f4e105813aac03a881c051b9207209c9cc709795deb2651d1c144a43c2838428c6762252c421c2dd53dae688f54aeb222692fd2663d0f180d5741) (l 0x336e0cdd2dc6b006cc290f011a9b821b8e92c2e66545919f4d402daca0ad4e6217d413cd9423de0a7c58c2800c65514a3e5c4df66fc452a6e0200f5852ae06623ce6cc5ff9394fe4a6aac5159842fe7d371a04dec4f4200cc0618967b1e30800ba5512c56280d475700107a815558a27f768d919c27545cf37112f401571fe56 0x19fbc4c1c49a8db58d2bd1400f7e914b852bf4306e45627836af156fa889650a7d5009ce11faa2d73acaab2920036b5af24c1a98327eb6308a1480ca1eaac71cc9690bb7a9ab572e50264696aaa2070a6594193ae6c800e23574dc6a1a556a9308039a20060066147a005504144ca2a5041f8570c4f20616a802902ad5b5126 0xbe20835ac1410903112875c6784222668924e1853f9832d52b2a546dc5ab998708ef9794132b16b74215c2a88003ab90c53d100901179a8914feb1b5019cf120ac7151aaed72639d6575959c13064b08d88348aeb9013ae68e1cb14d01250bab94109a308e0c259b53693305046d884ce5b2870b4553aa2889c18d2001ae2872 0xa47d02b53e1960a1d78732454431a418fd3d746d7842b05c910da1129e87f3644878e95142b88e07d818187c9845df18121650c2c1d422ef8872e04f5924ca85e708a1704444c4cd97c13084a4ab05c13085fe434850a4b3611341f0c39e68881ed96e0728503854c4ad423898de1b4b05112a0c9b8e74e70b8029b04d450a50 0x452e112940626d4fd88e2074019307826a001ee6514a99d50f77c2a11640a635981302820e8c919642b99bb5971656408524a494a040ce80bd8a21ca0694bab6d418574182188abb1612ba0243576b9415003889c3714500ea8a51370026a002ff261c182d5a218d3e81128ad5d2a8eb898003a9b0289201a46199307326a0e0 0x17598d017e01904d2303df6a51c4030cc983c1350705220a5f0790d11be068a26a7f73acc0d5c405f92456aa7ff0b54180d2cddb94c10c6f3fd8fee5aa88ec44c2153317f125e4a29533acbd60649270118d00673e51257aa562881c000ec4f2b8e03ed614b062a62215d608452e1129885067ca24fd8bd50e20c54c443dfa08 0x28885af94ac0e014610432a881b8f358292c225d832aff23abb9049ed8806919306a0e0855912a3c801e09818ef9553ae9091d4c2a9359612eac26002092052887301d58d00046ac36ae94bc4eb2324f841cc10bbd60c3ffb04110d8b6a822f30eb30351d5d7880a4d8b442ba819792ad6e29548cd979b002782496e2ba0117c 0x1170a003c51608a1e1875123550010398592faa55648a875d3124a9996664164808090c10d100c98351483316ea7a404830db9101a022cc288a738bf551038542cc542ae2aa292003869522f2307284600231c260133226957d2a19644ba5248505191aa5140c60a7a69e6ab65710dc0ca828a28af94ac0e0f27c8432a0a3ba2) (l 0x205bd3c4c5960ca856aa7f40233cf4b948035bd315d99a15c5ce64120d4a495025f610087c2067a00003a83fd2d751c26046cad13cb401208408d860d232066a422566a496b5323752c2012087b0a4a9e055c76b6b28e08859798aac15796b4e494aae020ef3003033618c8640664c1eca90ae020ef300303361a5832106c055 0x83eae9b65460a0f3aa35720326a3fd4337aa8dd466a4ea4d57a2a908b59b90016a9109d2b50d8325f83cba16ea409669d28021f4f311f5c72200655e477c5606ea30f8b5633001042066c36c2a46384c4bd1470b54249b48c5d60ea09a23e31a95f2d0bd75241c4045e6a32066a422966c498bcf5cc1f4d705b188cf3d2e5730 0xcdcbdc0639580090ea902b6b93236a0111b280880530941a6ed62b51317452bb0c7abab2019a903519070a88bb475b207219a46384d8ef4a908f59d995aeb8945406add5aa116abd9406408412bdc1aa13100e0c2061ba4d09b9a58f766e4b2058b6a303ab0c1aa54bdd1cf1a30986c3054a027d042269aa589971465632525f 0xd4ee7e706640317214ab3b835c5ee0020164051eaa55f48a64a557e3d892bad094b28025a30fa8eac795f6a716ef54a2959498eecae9019e721740400041047cb5a2957af2555e814b949a8058c547aafa5a406a83c970452cdfbdc75a4018be37a621899001d192ffc3aadae4c81962fdd30943b0ff2365f703c9c413293551 0x34b2e9549ae89449d55caf020291f82f53b1031c08201c184ba0997a4b8aa4cb2892c0257c9d4191e319a0ccb8520a43c08ad7aa837dad70cb95584bf75d1f393aab9a4d33a593c002436a4e9d2eae5d8b74b8b689d00e405a705203091689ff06989961c0a498a9dbe19a90324f4896fa4e299728b2e39574ab532e5649dab8 0x35a97d0bc470b810147eaa3f8781c494069418a9863189294835ab529e96f14ba8a7d005713c3ca967491861c51d5c042a24d1692ac8016364085788a65fb9e8fd55afd83212ecc930be0b0992f459a28c941472ae909f0595cc15f1d292c5d12893a102b0632abc10547ca79585aa55fc7b22585a1ae78002e459e2a689e197 0xb369449b3b5729f20d95bd3f4c008d951a87426bbf4ba2e5004407ad289a676a7e910118a42ba52d4268c5feff5212b4d57c7a2b88e89749696438b9d6d08255eaa4c1f02c169414732fd8ae9400486a8d43a135dfa5d12310097044d3203c4cf35096729062ed56941e086de2942581321e1862856e990ad41d226456050a24 0x6a0a3a174e48ab502d4270bdd5dca0e40040443c0099ba9f09d2d555f0b8ba451909732008c6b137cee4ed50560c59c3319c4db5d5205daa39c0e1a4204d3b22a34c99b202081203c4cf3b93508d7b263644c0b07a6c64352f7df8a4c7abb520a55f01473aa70b515365ecba627c16d490ad94ca911499e1519dab9c9b6478a0))
(n (l 0x57d8d94a5207d2846f50c3900d70a9c39524dbe4101d2b3a41cb3a3958e540869056b991eeae4167b429e2d6500c5c4daab6c9877e338e46a1d066a8c43951d1c8abb72465345c005a8841a890090f004418a4c2f82c274be166cab44e1648a0a3a57504f82ea80ca06da475d670a354c8024e83a08032546263589bedb11624 0xbad5634722fadb89ed4a47cd547e41a60901c2c4cd7c911602a9d5001042c85f2a9e2ac5d91017b49f0ab1a08dad329440501180864d227eabf40c72a8e01636429836db825fb82d545bf031e72c4e7031448d30940a7c08000d788108dd76875253c4143e0987cad8c8355d4a018b89c588a97949c6ce946a74a1d04046206a 0x415218eed4b30db55fdc4ca0b8b9cad1f122ec770aad558aaf5132c91508a04f804986b539154044065527137eaa88c1d494a63517142b165021042d06227f80f3784c4aad50f055e04f764c2ac1ba60e707531ccf6546b952edae49ec17601442443c6c386b20a838c0df22d31bc02107d40aadc92263b1ee1c9634a315810d 0xbc141d6ef2382ea19427792244c3d23ccd06e8333b2a919d7493f452651bb0e61880c83604ca44a48f70991c40cd066a41557709d58adc4eb524ce0d4bc7143c00930c039d28a177a4a4f1e2dc8ca957ab9e5de9506704a93ea973e325a4989163db9e55052a40068e7ba94888b04b833193f8a3924148e21d05008d056660a5 0x7546153911627b0ce92464021b29a5163fa4ca8656a5e10a003bc20204092669ef8f80d254025e2bbf2018b8a358c2818cf14caa085a88088a92f28f46601d2a5ba0f39a9738538a41900ef186ec59cf518827618354a965944f3320f348e9f715f80cd42149314a96ce335b49df1de900c5c8baf7ca8940434e90a0533b5322 0xaecd4291429ba703319093ef941781ee78a48a482a7182998802c811c5572ac96d360a8028c819878a42015a9f13a8a620b810a479a20f3598bc11c5250bc000c29498b6b3c0266517148b1950390910ea932902b6b36a4002673acf026b1e291d4b2a987cccae1ac18e8c9b2924a8c9f8066a41b1482215885dd20ad9824f77 0x5e19bc1e9125a8fd610a3a294e343b8521e04571435d20039a2b88288a9440952886022525452c714332414ea6950f10aa012ea78c915468a2050d5532945506627da739a1e990c0e05614c9402d8cd90d9cf04807d520833e533a8b8a5510c004a0a8334e7333d223c5381565305800f124bf80113062a5e4a3ab93ecf15fa0 0x3055a92c3d49054a882e00241534c040090f034af75061a129ad6f450ea033df43a675cc026cb30983e22e34ea50359d178b526d427f86361215f86a9d2a9079204a41bb3a622af85ef896501402f593e31aa0e18c29095c69c820291d5d4a81b7156184aead789630c5c935d04c081f11073a00ac248d77573a790882e996f5) (l 0x90b12fe1c91695d1142cc23ecb0d3cd2d48459c91f97444b20f777d0e852330b37f948c82040fb2e0934c507025a2598ec044d14e9032b31436af8504e0cb225033e64b1932158790010cc9002110154bc626c506996a88605255546ac7d44c41d8a06efae791d0a4af938207d86ea204e27ce9d44d00425456613269ea374b1 0x728464a50092b2c4d40e79e8e4900b7a0f93ed907e2cc369888a2e345c30a08a418e08d67353a3d8ee1491836125132004db498879e04704817468bb83852cf1c9b556ab81e69d72c9b58aa397fe4841d7c67d07cc56cab95aaadc88715f2b06555a818959492a002555892ac8943dfe3ecde130d3f9a63b8f679cadd4641829 0xc9063157a82896949301909148ce2a0024c77657480cf6e79e20d70cbe188b7c41fb141090eadc1731d047d195991e822126e2b05250094218a8a21b40de58b7e0023a3ac6fc5ba926280c9617b845c7525d0b2a3206648314824ab949301108948ce0b1f5e73cc6f888466cf39e3677d9db2012d20bf078c35ab179041e5233 0x9abc124caea4cb80c82601291bfd49eb1853b5c6419a0cc90c4d90562bcd34a539acd14430612e2a5164ca06205214252300c95143c320b6a052320664802cac14e4a04213264679d7244c7147dd942c3146d480795faa027ec0d201939e618c45be3f55d489e66a933bc90a4f50dab339642326a81096562cbdf3485171740c 0xb5893dc2155a26c3c973883fd7535b248538a478496df213222d1bb80d31b1a92c8341483fc51771372375248000d4cc55da48e0525b59dbf5560124981cae8c6979e403f190b1a629d545c59acd94430712f2a59650a083f86688f4645dd4e4bd0d44df5d54d9cbf8381482050f1086001323988fab82f59e80cae1ad581214 0x7052232426a4595163908ecf7a68b82392e223a4747f0aa50a5692ae018651af64dace89f092fffa800129aa98aa0a94d6d4d30cced71ba5e919a88a9215e5c31fcc045490090519c2886102183035302a61654ab55a729dd6947c192a9513734af3d6293a424b0aaa7b26d63a90c8267bcad17a04432fa9a74d53b2ba802219 0xe0108062e4c16a8a7d5fb188ba72e65885dadf4814b04af155c4004046ccd42e2ae66e469c88b62033b5a853ac5232f0064033e2fa88b8ba597adf0810d24f50c3ca13d1540026674cda0da4a13d0d3154a0267ce5e0af965b4fd9f544bf3f1d86af9fc0f1188212d552f835737d76b238148f6761144c80136d303e04103078 0x9580bdc20a219a097225c6658a568c801004652b782c875e55dcc354cebdb2092e2219a0573a50a67a2871212984d8d41288007d66cc718d42400f0b97ec9f61010026ee4044baef069c52188862fb8927f93da341d054031717cb3350194cf006aea805041682ca6c6718c695816196115eaabc80480c94d6a1665c8f5ca465) (l 0x5199e217c1070710009464f344d7c270e5d643343a98d4deb2c542d8308d0af54865484497c050caac2c7ee750866855ca17310f2525ac5999a3bc508b84251789393373546075215de9960064b11866b534ae20fb0f74a0d4b862aaf14aa645bac2c297568808390ae0ea2c00c962320d0b873eb2227f40d1851ea72e593a9a 0xd0613d5216c6a5a4252be00111303c969961cb9571c040192e2d38293f3ac08b7b29690f2680116c46085962e00cae9961320084928b862ab114aaa330ceb0c6bc4019f07b81b4261461e0714b54bcb59814888ed22063e5cc5fe06232159066e920720b299c514e0b5f524c02ac65f11442945e34e20840dc58612c9d27c786 0xdbfc4b4c65a9e8a2e484aa94a26f01250cef11c994ab363ea404051bf1c012ebc09a71486220c7ac3f1ec8dac0856e65c6627340f3f03206e9d459e4b67320167044040778a2cd0a5fb9863a3cc54aab9ca42800e24cb965ab15538ae38806113f7360517278a4980958ebe32895bd24010c6a01297800a642b01e18609800bd 0x4947912893be7f526b50a13aacc540434ec6b185fc090652f98a314e8aca51c0d18a8b8b214aaa330ceb0caa647112f5392b21613f21452b1517163295546619d6191788030bea0625c004da717bfc144004971698149904942278080327a0999821b46a407219ba8842cf73a8378093e23f52025548288a6f0070269c521882 0xeaaf6bc695ef372fb12998026d6bf64d8a88f965653b8a001c9119a98ad9891ba9f83c9178018b94058bfe64a75524fce4907cc644720a93b2819596a2af008698999c2a95019b22a35632bd2678f55645ed78d3c60037b4f545c598d2065b3f5c6a83aa90b6b065be064cb0033225c5f6478e2b2e5320107e0030024c4b5982 0x1eac7172a6ceaf1a41412a4cbdcf222c00c689b8b0c2593a4f8f3cc323a958a31e32e0e6b6222757729203223905881d598a021a62659551cb1a558c0073a554a043716184b2749f1e1946217d9e590107018c753c65c147699a54e4bd20b0d2646d4c933261845801880b1c9574d0b1aaa403a98e694a64cb0031c4cf3a4a41 0x2c98c1430a9a10c1e2c9f1905640a027c7d0316f89a4a7359cabccbc69453e2d50dbca381a47cd18db100555875160065ed0d53d5000b23c7650300c4164a30123aa893e58be7fa2480c849829455e34c4cb42ac6996be4f1814ba88e4705b31232f0304f4a192018b944567aa454cea022033a02ad5039cf3a41c2bdaf1a001 0x426453d278a18b80869861f9d36f5d398bfd7430c137aabda5d04488843a8fab2655561226d4c996006674805472ab300c5ca5a9a76f5717c0e4a660314cb5f278c184dca092b1828898ea59891979a723a78c8f9a39120b4507124d00bf2298523ac914eea2028159ea8455aca032f759a4ed5aabd644cbd91f81170174933a) (l 0x640c94a0213c2cd54f4a7d549a0f2226b040851c442cf9994e4398faa0c70b2d2f430497bc7d0193e25c5320757082a1bc6d2ca30c14c14bd0108193559f13f395837a48cbc00c5ca5a81eff81bd7b93e20621bc6d2ca30c14bd1f9cac0e11bd0c1327c1e1f550d697264dba0bcb8faf7020a07fb25c03291978018b8f1b8ae0 0x12c06692dce9f89915acfcb1d4815242884fc0bd88062e35d698a4c2d00a49546aaf95f213e000532a805e9540a18c64134cd6008c72067a2594bd9f700884143c560b8b4cfaa0130174c300318b20800ba90180221e32bceb4c216125287b318832d000e53a921dde56ad5021911ba19aa9f54a47372df150d664d992e65580 0x2352523659424d0de90fe06a8d10879da912e6aa23406525d3c814b9d079a02375bb2949ef99219b2805001b31f6bf524a53d2d015232f044508a232018b94e56ca9f02c0292756d99b2dd15680114da80483514dd15289696199692e845ce83c28e02fe8492b355160149328d95f4b7553e134a61c6679511141acfd5da86c9 0x8c8b0033485d2647e15ac3c846a508de8145f81227515ae641c28d95faa037ca57b0cdd5f8cfd81898c8b0030e6ae2f9b92094f8a91978243765262a25f9421e00480ca157447e85f4403171b6b505f413d282a503de15ba414160f85a0989c2810ca57ee53aa252865a81a0164c59e0626322c01a8107f033d879044cc2f760 0xb2d550a9460120222927c3b16f6b7a53e03c1e904ff253ea4ef14ec10b299a84c8be1241650d38c4710013432d63d81e4e153ac32ae6573aba970cb54530c13fc14f28b8dc5a8a9f544c50eb43500111b8041b2c0ec808bac3a89441846b748596715decb600041c92c9ba87861a95966325a532cd7648231a558e85a6062561 0x755d6a0d714d5ec76ab606c9c44142627aa325f93c65c5a65d601f800a24e022033a72e05fe151294565ca2a28b50211679d681898c8b09eb16dafa8168a7e16ba0afe058eb30704a7a0c9ec2e120a0b07c1313c58d2b2ec820b7c8a48056c8b6cc21c10b5d7d4cb702d4d486e988cc17399da8715d2adf5d8100101900de8a 0x18b89548a11b03521fdd04660d74a17389514469ec171ad8f2a062273998665f8a86acfb0de3e466074655c7d414128aca31568161c8708a32029ee27a38ccf9433620004045c2aa35a3a80cc7140a4a4b2f5acfb0de09cef8970b0f263271172b0621627ab9ff3080c5752813e3432769960063e68e4483a7a22875a22bd8d6 0x28a8e2e0246c09769a0ae3d6ce70451c0d0e09f29116ad1a02e397cc8a86443a94155b78470caecc423e0f0e0a686647fe45a51caed510283d46e9d667eb8d5001a4ab10022042072a5571afcc847c11b7580d488314dced40d773c9555ecb616816014982e15464d8d18a51ab9e8950013d0085c867eb1d5a42866c400480c8) (l 0xf488e7ace2248511e8b9d98e7bae22fc511e3a260a2398b1eb22ef15da381a25fe704002012022f640327e0dd045c00ef2f65b943509a8915e2af350213526200c6d2922ae7501a8c4a49770410416552a744c153931524622bbc01470347ca2eb0090111ba771a12e416007b046a30291579280cb100720a2a85029482b995f 0xd29253d2ff0804b10925d210f25c1cac132fdcf4fc118b050583e168a42d454097a32a316a4a5e0d08062e5815d6bbc20c2845001019e72a0751a907956adf54067ee4143e04eb385752eec82c838ab17f063a441904a7a6900a0b1465001fb10ce9eb375dd105106955af589353c2c058048cce69d409569cae85ee208bbc09 0xaef2018b8ec5b0a8293a5fc9445ddc54adcacf85a292a0855728d88408108008792497f84f83d2bb0e55664a3a952d8922121a145c024d144546b1121718e0a681caa51eabe647b7a24c97ba69613ad2925009623486b3a50e0976911ef320c92426e694b613ad27cb3d5569711a8a15eea0c44e7330ccbf150d59cdcf60225a 0x32a35b093c2b96f95db42e3131e1b34c50cabe648195d8c84575e526a8e52f06c403172c4a012f757a944bd11f20e92a255152800ced690aed51b9df107108957a814ce0f60224657fd29250f228eec99664118188b063208fad857d83531d046dfd3d9218f9e945a65634a526a518b07a54974849aff4ab5bb4cc948501bc0a 0x59298567ca9151d14dad5d42841040a50de7d23eda5ebc6b140e980296b485a728b15f6b995b3dca108d028b41f2d09a959665e0e08062e591562a2efc66ef5302cf5520b565099039031930091c94d2ed8c2659947016c6f038c58047c0df05cd18184042c4009a63d414694552b84cb328e02cb00ea9e107382e6aae680daa 0x80406ac0c23640b9821c2122131e83ba674942b6112e11a79172b050585a29aa0df4c1098ce80240054b75028516abf1696bc121124878d6281e30053169ea2d57e2e6945d7027c00660b4884b991daa5095ac1404abcc8082d526fa7411a8006863a898e2888eca34baa958062e287fd28e488b818c9945808bc1534bb720c5 0x11f6351b33de84c05500017885b0bf2682ad555bf422f9d526002219475954e2c55522a9d5ad2a95b32c2a7361ac296505a16dbb4804a7a7c09557991b2f3a2cb2629ca2a7255421ef3a050bd7f3a4aa837d460a9c02152dd40a5698bc22122c43c5404409fbf247aa6175440040c41242a4766b0b5759faa6d41aab3584b43f 0xbb57d95d2b87e0531a54b2a896bea39818a958b9f642ee4ec211ddb4d61d54e8f83ad610540b0200040aaad720175be7b0318550aef4b5147491464aaa59332c003972a058bad41c62d351d255da27c9f58b2fd1702397367d0aa0e21922bd0fe4a26d38670a887eb0097f04b7706aa05d4604039424b42ad5431f7cc04a7eb0) (l 0xa20950233ca002085720a36b0c6acf0d058da75c538a69ba32efca596beae577b54fab60013226e8826145031092daaba55dabecc69544b49b593a008e81d8e601049d7f4ec0214c2d7efb454f2b126558f4065fa0429803afa5eb5849502c082bab01015431fa815ad46bbf29354fad717925acad8004c89ba2042145092daa 0x5cef6b081a4bad7782cd716d3600c52a2192f29446cad45e94d260b28a73015547019522878d952ca2758fc5c6f2abac6b1f553ac0084972504e204b2c32abf56b1ec9528111e5a8c2cafc2c845956699f6638a083a98455f6764426b2a5992e83cbd556ff730f09e6092dca09855576a53f0405537dcab8523021d740c72c9f 0xc7529e94ee4763c952b5648acf36a4da7a832028872694ee4a887222bc55332114fccef33ada1b7408ab2897ae59ce291972ffa4b3fe290614e2aa16caa1a56029755fe640b9e5d0aaa5420ea9bc9d0b802404400596e173820d09af245b66424b266f8164bef0629510c8d85f96dca8559c66424b266f99b66b1ec020047aa4 0x89d7a650928c85bbdf8b24c1033dda650f04868e34cad53851464d0280c810840085f8a22c3207856288df5d19d4953aa11c5f3f5d5f8ab81001082088b79569940aa140c80ef15969df93414e68bad5cbca3855573d28a6d6072433ac81e5312b5d608758b515092f0a09381482882639c18da5558b2550fab1542255aa3a42 0x8fd051fd0a0714838dc01032a57c09d86e7c004556de3bc92c994fa128ab57946cff040cfb0bac4db781205cbf3df8a5912ded1800bb1db422451a23e0b3618d5a9d554f3aa572cc140c4ac2d5f4a4165b028cc33c240a4c6380d8050aa95e01254432008a7943cea198accd668a0402567044d83ab39eacb41c53ac20332228 0x59b72acd760ab2589ac4948ab08500ba1a858f64c594c2f64a0434a4956f17d3c8211368194fd0003cc54e2662013c24113706b8abd79a4285127d41001fa280784ae010f048224ca45deb4226ab53e055c1ac3403cc47656c50bfe7645b7202bd79a444ac850a1e0170df7e5b0942ac1682b115eb98a290d40460ca98240cf 0x2f01130bb8acb5552ab55242c2d68ca193dc3195039a4d80e019d160c22b9014b43eb7a4c010bf9582db8966692b45e818a2919612b4450290b9332cad4005a0e652a07e835dac549f7001b79a61341c1aba9581a0676055657aef8ab1654a523e0d5d4ac0ec0aacaf5b81df1b406c16daa8f3148b34a9545f410ea81e9d0009 0x2a58467a80e9a30d49b0f5ae29972aa956ca0021a2b1925618bdd31a50412afb44e6c386538a182764b1bea0385d8952bc1410ea81e8087069a065838255ead6750d0b000820b65e91d9ac6144eacd5d118ab6f52b8271255ace8086280f4162822c17d7418292ed2d97a4728bc072627566aac7cd27b3a35ea65592c5940251) (l 0x9cb11578b0290f95c28089c91496f5c63d340cf2cd419e687ba680e4d4a90537130d3ebb63ec409284b1b8e8acb029050397406ce32e8ab75db29a9306a95ef98e2a20ef60009bc804cc1692b19525a828c395e2c044387d8b6a44853cb498209b4966b65a42b06a85001ef18da92941261aa55f7a922dcb050958ac615385b6 0x18d8e29ffa593651828484f50018a2888e254336b2fa9156ce24085c80f4955e203686ada26581b0f5ae49e695ba8200f5c45180021e3b5349af9563ea9399a72aa8f34004ae940840e7c84a0b215079ed19aac4d442562abd5bd2a5d3a59fccbd5892b43c0a2f6004800f008bb1b541049ae1c98659ccd7b055eabb5bc2c714 0xc5f46191a3775d2b9962100954a7e0ddab5fa335c8067bf1156ca166f404331948c8c384bc0e3a9230cd668bd83408770ef55a26230a458396730b885742f2b6029cd51af58297eef2a8a2e98c5444a19c35b8de143b14ad6b4db0263b9e5aeab355fadf17e2ca0a013155352392cdd4467cc67068c04c003829468bf159c102 0x1708d261e58e38d2d4768562b1b92b18a15b2b4a025c95630fd1016893df4b28d602dd5a35e3496e74260394b5a62b0557eac053a294540462ca243385f39d2b80016ebe96b04ca5aa34e0e3857682550f0a360cc0f70015e2e8ec0b40f4102e14739638e036cfc21ac774ec032d8238b3cc5bd2e524d041963be156cfc4d170 0xce95b25512f0396128209a906741385563a96cf845dba8e95c0ac853e29067b5a028b096541463ca062322880035221e099ee20e55967ea3956fa96141263aa2b2d1b609710fd93816537570c93fc180dd686bc35090aca0731b5149c82b75788670710aaa668eae2eb126c47a246ca2a698cc923d4e076539d103158d919abb 0x5f70251752488d970150cfeac457c3aea5878a89f47b15e5232c96685e109e10c9bb563a97596ee365901f29e32849935449c007b07d6974bf4130cd171452b1f57a17da52651878a550494b045f62bba0463ae0b943cd72820cb92b12cde90f03eb724562dd7845d897ca962b1f57da06d527825291dd081002903162af94fb 0xb8544b7c628cf348cd1f3255456445134c5eca8f40d32587a0c92025bbfd5d84ef8df5f0882ce857c0722a516033227e5ba0c94485885988088513332b239547ae31d5927f830019c2a28b0a1f2afc564a3cb465b47e7eae39fab4ffc26a2142f313dcc83714e21742a624e1d723956817c828a2be31d2a810e85e10975afcad 0x48ed219d89b2c0a4281e2cd8b754e78e5c3a89ef946a4f19b9928bf41469aa85832445769c2668aaa2e8eada01e2f60f68ad3e485e03c92a4fe15488012212a21c9495e4a8e5646424cb296fe3d565a81ee022419f9686ae352e2834c8545e78e49ee9c346a8cf096da46e39bba68f992aa4b855dc29f5682a1f3c82a202c8b4) (l 0xea98789bf9099f320e5616b6b885a22b314242ea838c8946072eae45001f6a0a18aa0335857e22af916e28a36a54b0402e994be82cc571bcee9b03c20ba5ea930c1c50a78ce215687643913e6c1f88abe45b8a297aa4c304cc0805d6217d05c6f3ba2d5d94b816cc518ab85eac3155f8ed14ac6ac645d05ca073ce0008850597 0xb7da6c158ef158c08001f3ab9a8f5424cd2b8cec04323254b36328d5986ba0c940264e404718ad0567ab397d868ea41573a84480c8cc8f94a2902dbc0207cbdc3ce4e1692e37810d00bcc8d7650f848005e591af94ad4f226a580c88ca8872067455f511fa8048ed64a424079189cc2b9579c275a70409513126445d1ac06bc 0xaeb51b9bf2fe97e8daa98042524b3c79190545a2a27390500902931284cc9d46a5d2b2832158e040573468ec650c955c1611c0078bd969431631256001c636d369349b45484ad0509336aad58504c71ea002615091932ba16a8b5359390211a1562feb48021948ade5fa580ad63baa61f3d50624da8a668502e8106839949641 0xaa6010f72131d44ca92bd7e2e520d420c215c072de9128106b33e71c72243caba9a6ca4f7200245c75808c6c3be7c64046eebf02c751b2c287e7ac6e4158816ea166081cd0e543ca528a36077874a047c0b1d720a18fb11560ae1e394032cdd35a1d696b69b3f9f56b935fd171bf8ca293925019039090c8a1539e594ab4d48a 0xf8e84845c00f656e3d9695a65022b4a5078195852810f174e42de569abf22475662b59724a61ad5462cb77d9a835e89746a01212199656a393a0576a9803b5ef41170b08c5878001478f2d0557904b081ec8da58118b2917cbb2d30a0d546de4638418e428df9ab2d5d5a4e65259042df6b7c0010704c75180862efcbfa5fa36 0x3782d3080be216d2f6c58f83435d7e84065c30704c0017519cad85190b31d29c9e6366004ff8d79408a7a9195d577a9a165aa3b26e54d6d35f726027c2ae2cb0861408695a9aa4754e1f027502bbbc674963ca4a2482f69ed9c2aa9244392fc4daa15495e9a2071a361da1223f068b6197ae4934d9807451d50a000d876827e5 0x4a56e58ed2e8405302a4db114dcb126157cb5d7ec5e2a0532f35b57cacd533cae9699c9e83b56797cc23406d65e574dabb4f984004e4f39b318ca467fcac75e5afa81150578ad34825e57736142434acb9478746af0515780453ef9d9021562fe97ebc89a8a580186e4ba5f97f4bf5e4458018b23293ed236c384244af7ded56 0xbb691be9d26ac04532e8ad90bb7500ab4ccb1d85408d43d46a439048902c68202f38a25db56ba04dcca4d755f287915ac3e333cbf5265e44c9947d69b6058018ce5cb2fdcb8be03246325c66784415191d41eab695a2b9752cfe0ac8a5bb95dc0036e0359315b6a121ad660ba557928abd452093804810bcd69e6a4a0623e206))
(n (l 0x685022b2a0d2e2570c8a40c6b2c27e0c291235dbd97599d281bdd49f99d32241161d69c3e3c8008048f81a1d94897b884fd69e74e1c808f4881d5c07d618027452bce2b816b0b36506170a9878437427e04ecc4535db0d6d0633d8762c1e8ec85ee912b51eb3186d0e6963110f7b22bd85d6c322a199fec09b8d2cbca910e171 0xd170a812e8e31f9fd61373d5e013ed049cc552a79582c00c029f426f2d403208932904dcf5780412716006014b157d09f6aa02a79586f28c822402fdc95bcba4f15fdea44838853a0198a3d80f48234cc01b867b175962d77c0aed075e755c2ab1e1d0bed3871f0680d3beb37567ab81e1e027fe2d857cad9d410a3a7d996c8b 0x97a24ecb3aa17fed5f54e18b09f142fb694c635802b2f146f2fc4a09725a8023e46fbd082ef65a6f2f58f64123259050c143048de5411f319510f6f29468278109511d5400726c5ce9b19d56c5df57c0ff584dcc557abc02093bd0aa07da560642a78b039362fe05bcb9d558c0c177ca344fbf24ea8a3eda447d72d8414dc5f9 0x1cda672b01e448544bbf4462f6fae98dff24620ef1515f4a475712ab4ed9571ae7d5644bad6940e7c2a003865095b4be3f2f074b66f2bd97427e6b4845c005ff970960c0037252cf744c00214b23aab4c5c6d51f3662fc96f2a59151695cf65699c9d67c0f44946e15e99449e001e240f8bf79d1232e4a824e80f4197aa7e4b7 0x67c0925590a720187d65d60020ef391402a5fb8490d5872cecf9140441275eba052b2bf1420456ba8161dca3f33521c98a4bf4580a1454ad3b1215c6ae1509fc8ca5bb94d4bb6e0563a0f25c193079722b864721278d75ca985ada8208049555f6a39556142e182a9b12af899de67588c4a8afa57128c2e22569b842b895a6b2 0x12001011ec10d3acacb69fbea41aa795a52a33d6bbd37adeb523f52616a1cd2585811dbc87a95167c400594b235f53f62399c812269762ba25af2f556c8be4500900fca3732cf1494424433ff14727f2b9d44c062839745aea961c545162ea1a9fcc900999f23cb3fc3f43524887212d4024c0882ef4f608048d1115703d6764 0xf96e8719ee3f53f63b35d22f5d7cca9b5b02e30ab6fac5001f1200928b002a39066e8502acf94b4b00526174a80ce4cf34a39da81e5161533e31084cc31038b2d4f458d24272ca51378095882c27f63f43a3509913dfdc975811569fc2a2aacfc861765093ea630b1a5a5a879205d929657cab3d54d2d7d4967fe51c9feae85f 0x4f2818d8d49e5f483497aef13521ea0128008186536e22ec0929c56129667b5a52d3140eb4050b170abad74ea9d5029b12938f754027a691d6732828b017b44f6a795a42d29434c79acbbf2392a4d419293329a2aa090833da94d3251e5580a76411304fd524657502aa090833cab014ec82264cc28e90aaa2e497e50a39c795) (l 0x440452c09781c752bcb803745ce83cf8b293f2a5c5774df3423f24598f6e285557430f54033dd087abcac0cab1ab5db17d8b44572aead78e4f4a31f11bdac69636a997ea956a719083512dfd4065dca0b5302c194345deaa15049b32948f8540a442ff32c5984c72eeb443d869ec0f40602543074eed39af887c1a206a172ec5 0xa3105b8de41cbca81fee84066acd25b9d079016eb51829a297a1a034033c44d268c49a07025e4778046006a1af2fe29f2b4fe571c0247c1a034c81f117328780e04bc8ef008c00d435e5fc53e56548048f834068ff458b3098e5e57b008981e868d59d61b4c0c07025e4778046000a5af2fe29f287c0d1347fa302f8b8c478bc 0xb1ee9eca7428fd48afef1a1f0341e207a64a86d7108f70f56a8095772ba15e4aa45b4aa25e063c541ca1d3e25340617c8a083515412800804808830954d1d473051c0a8188f30e11dd0d1aa78c81d5d456073ed3e0a0c583ab995e0add50b2f8943656356b512d9d6daa533ed5a2abf00020a25250319a20721a0596ef14b0f4 0x7c0d3ce526b6aca470301b63ba065b62593571e8c321b2c20a65585a9597e2f541ea05aba60a21968f73a9760ae85e56f057a2a9d50ca003495532838dad4ae594bc403d0658f56a80a577ad181335963e068d3f711d65a7e42f25701c02a51eb943c563f12449c00506a0120233400cda9690a562f350690caf954127c6434e 0x993031f88afe0dd9bd32ac0823e7a0bb17a00f232b7536ada27b6dcd1591d0180ca7195f30cc6fa40821a4bd7a0b45e9621cdc02e741e79d5d0950a527a3dc12f795800b8aeba065ea8e98315e2a115332c315d6af55d8a95d4b6a39fc5839f051908343a804d2954ea0f36c52c10599a20723025eba041373af127e22bfa608 0x1cad9ec4881cf55e1e8b2f50017b2cd10390d0e842cb788818961dc87861868c55e92954c8b758e35d0b742dc6962e8775aa1b54281070411dd095351d2c4963cd445f64c0c74abf05852dab8beac768ea147b251cca470011901c54a906885f8a808fa1418550a1036d5a5abd95eaa12533ac354b24425f837a3ba065b64652 0x3b22207415787aacc1784a01206051446433bf287a800c3d416b5232a5b8a8799d2f630d2256b2a523a59c80b52ebb8c26b4c52d10cd5cfd31d2d868309ec44ad6570ea2ff3354d50e9592c34116a9566016ec0ae1141c20edca04b9e0c34d43d97c50208343ada8fc56dca22fe74eec8261e0c9e95a6296896ef118a7b19a16 0xb97e0c8aad4b714a653c11c5020012165b8a9ad622a5d2bc00c894bdd664bc45b411fe682e25552aad5b82970881d155e1ecb315e1a808890da1844cf5c42aa1558a8f362d038f82217cca043be168cef09258262041e23ed275224ad4ecbb84caa70365d3c86186509220b533285adadc9416a0c507aa32f6f57c2d354d2a5b) (l 0x16a204d652cf6eb5057dadc94bc76a440e9aaf0f8599af154130f3daa0026c5892f18a50125021131c029b6d28bc4baeb452765de2e753836aae1fb00d97fa40119d6a247eb7f333588548a14dca96baa7a4b0240da83549fa241245408e0e3e041ab1499648248aa901ac40799a56aa2940078ea09ab88794f5f42881d254a0 0xba827cb51020090aabf9770440eb2af0fb59b2f2140e412f9255a7352f5a6aae115a08e50015829e11078e56baf2d403f7c204f70440eb2af0fb59b281cea4881004f248555fcaadb8a481897fe32008dd56a6a6121e7c14064deb1559e3082d2ba28a28a083ecf65f940835247dae6b5152f907d816ec2a83856b2589073bd5 0x9630a022bc3f9566a0026437856ca8288b0818ad0a65251c423036acda09c08161160d00c945c017faa00246737d40c0410e2d895aea6328d7a41483aaa8261e7c94e2b175190025780491597ea814906042456ecb5453110f3e2a7058b28c8002bc0208a8bf140848302120af66015846a2aa6782c7bfc0a780071cab050c26 0x60e661043f2a4d6c4ba87228cee2c1a65616f4ab37c0d4cc5637829a5452b3650d2800af00c30051717c2f5ab40309a8ac99e0b1eff029e3c2021c92827cf55a2de55b6ac2611412c40ed2ce9403fd69102c22029e3100130b0097b00440643cfa281c828c096aea7358ca994af00b22d2ff50398516a53292804c3cf9a8189c 0xcd422aff5de29a4881de59f29dd63aa9407540657881a83c8c4c194d0a0e004e596fabee58c57e0c1d874b7546189beb901b63d25ada42d3a1a0881dd59ea9d9638a94071404578812c1540072aaf25ddaac17c51d020a0e2302b65133e2e74752ffaded4ce454b3754a036a012bc40541a45e608b8d5b1288583ecac0810394 0x43b83a2c078698135c929e80fb0813ad5c4f5dae614085eaa6e5fb297ff5d5103c0b4053caf419989151af0cc26a520813a5a3ed5d52dbc5ca944ed43ea052bc0448cc9acc15610b1f5bfaf115f6a204ea70d60ea3220425933a51e93f1c4631125714974f6b23aba5386042e9406f4cbb53ae8baa002e96340e8b01e1a6115b 0xd7b8b3658f2e27e87a5b0ab856c0730a54482259241caa2204eb50da372f28b46df52919d1a164d2a616d4ba8b5d5808a30c0038a59d0bea1d67800484d5d6a6d6043c9075e980121350011cc067362e2618f86d010fc5530409d6a012cc1b171376df30a6a500fd9a8f4921e4818b2e28199ab0eaa0132681d3d98c92a28cd 0xca08226491b558013985ec9ff2da16708b46cbfce6ae00ad818daca602862e189922ecaae395aa62cd905fc6ab53d6639e5f92d90cdd4b367228c3d0436750b3ac4e8b4a8a95e0f82a6927d6d8b71512acdd244c1659942aeea90a9861641ad64b391d0b9c0cd756c0b8a50235b0ada1876450193d2a26c742856faa907d85a4) (l 0x958bdc5cb0c51028a170eab1aa154ca09e810ddd58ea2a258376904ec7e6a8968c59a11ea413b029238d72248c82148ec65bb2dd1418628411d6ad5726d0c6fa854c7badcd602a2257220861828dc99c2088472ca60c452b92c1844be4a72908f52de0b3e44bf51e85ab0d5d2a0a47b38d972558c12523e5dadb54e3472d8576 0xca45ac8e24bcf56cc1c4148729daa002c624bc7b53a401292b0c7c904494fc09db564b337248011ce1169d3ce2e441248183b9e440663e8b03548ab8df785baaa1d6dca0d2b53a715ab617de15c658f81a0215048a1daa15b26d788c78fc5de0b34c248e81011ce2c3661019493aa88120695a9d38ac56416b01490653ceecb0 0xa8443d941b032ad0b934e6e0e6207ab417a976aa33d9fca648760430431c87c9b89e2ef1aa27699cb42e4c6ad4b8449ac66af91ac7ca02b0355da145aa33d9f6269498a1b000ad0b92a8712f214411cf9ca920006f4a895b82ad6f7b5bc2ddd415d542e59402e10a9e520bbe2b67897f65079d49b60694412a39b034a00a2dbe 0xd05958004f04b815c1a8588694654c30a90928e96a4cd89334156d00994ba092e393008837009a12c68444e01710ae95580024005b3de0b34c248ea1031b0da040e524eaa0f358188a04a1ab8b508ef4a0bec2955ef20b03f4a43c3f4a9d6032aa5cc2bc16fca11380670616f054cafb14a90557bc654b6a75362cff5498afe2 0x3bea7505b482d23c029daf845c1ae05458b41ffd40cf6b5854b5460068460985be17ce540fe1f34ba0aa8694c54ed0013395479c8148c0c8ef81082da082919dae825c9845c1ae05683ffab0958ac02c0cf149801d07b4ec715a818c4570aa925bcaa75828ac573eaf750c1c0a17782eaf9a80032a55bfaa3bf24359c6e000a5 0x91a7682f91ee06c0012b1b10b338da8a7185d7987ada01b3f3456315ed904825b91958b2c516263d4215d370b03920b0097c2b3d30d6a7cae386925d000fa4b38f98017f00421654bad692d392660bff567ce4024087f8019782f9c826a03e7246050bbc1851d2002021019d59f397828e963d430b8e4dc24dc8af0e9f24024a 0x8a324a20ba02bd44d60ada3c8cae25626a84451620e5453b827a81eb9897a8108c280dae37b66bb41f293b341000c755888a45adc2be8f17f2a60042013e73e0259856cc85412c4b923c74e2ea042033c9857c3a7e2580ba067c69606b16b8750815bae955faa017825c428148788fd4494646340d8c8a8fae1543a60067ad51 0xa31b8d0205248575ea2821631f14184006d3113a5948327605004f3898ef300620c20324b8d598a743946e0652187f4400462c2265eac9204380f61f591b02064480271ab8c54f2e1542ad6ccb35eaead606a243aab730ea9d984f9418403754e04b069d326a28ad624fde73ea20038b55daea5602b1f2d9b7144477467c8966) (l 0x74170a32f36191440521ac8946c0a9410125768f671d3f96694459a4a9ac67ab938467c89668a19eb24812cf67c1afb1ff15c28cacdc7a8825c9741296284131404b5da3d9c231d3d66ae97b1c98524614435addc6b9250bf420712c10d033db3051cb2e55722aa35c52851a09686cb09760b085149f6200d9f8d240008c545c 0x179ece280b24a1a53059c422b18b3e09efac1958ebb5586acac85976694345002341a6602558238a11215f7a889886274cf5f723f51e52da340d8c8a18a0010112cb04e524c2e12b706093a1815315cf2ca444ffc80cf00a6008701f13f0236054dc8043bc3263713f4b85743229b0197862af281046c0a9412e4da99327e9b8 0x818c4d65aa3ea4a3a283b20423eb29571bc2ff6cc064084a2a7d5142080f31f55adf9304f28a3a7e75736b9a505f436db83049d0c0a98aeb16523040ca0a279820053c320f2825c8ea5ceae61436dc4b03b6584a2b41a660620be8059d8e06785ce71732aaa5c8a85fa0ce888b2576eb0f518149d9a082242be95ae4d732b2e5 0xa5b4681b1914d980096ac32b020fb10e546cb944074f9b0141a660720866d417d71bc084a2a99824ad6e59609cc0985c415b31b0267f06e0c1274302a62bac5948c1032828bcd0d8b044d41074f30ae378508e9060804cbd4045d4be15e198429673f5263a0dc360bf5c8a23aea5494a32f0d80f21c282040ea546664e2195a4 0x847a3a3295b7dda03924a503138b93088b4e1c168af501ab19d66333252c16b7d52756c14a2abb47b39d924fd14000cad5081b10110412aafd10ccc5a72082246e000e7941356ae51466538c3a60060e9a104d578808b5e19b82ce923e6a5a7000b009c5c817f880cc675734a0ceee5622b28504d58b935cfa90d5081891b24a 0x7b33b249fa28082f5907a2bd8b66d5bbb49ade6af91ac67647187c033a01e21e12fdca4b28598a924f1456d022a1027e49431717bc952af0202416823fdfc26525020646218f87b5ab333d4ed748d017d0b38003d827e0ccc1d7f65ee3bc798ba69c30d550cf53b5e935802d59c4f2932da0493804ff0ff488007571bd6b704a 0xcd447d0c5f5aa9d63a218ea75411267ce379945002925aae4eb07538f48ba55e7ab8d724415d341c02d84ba952419820d22c221ae6361328dca02229252363d430c884a44a9988a8ab58108e705203ca102f77548f9181ed0fd6a9750bdc3181f83f46d607567a803de420827e74244929e012819dc0f4971251cf20a10497e0 0xa7a905aea68680a02680af09ac7b53b5dc7d5298c2355c2fb35d5a4b1975963e068425e0aa10f0c481b6208102c6044a3fc8226509c880e37848e474753da1f274886a8224bd143183b22fb1f270a4154209271e1ba125644386a29b5d520d002669aa142415b9ad6e09cf9474fda2ec9760a17e89da06785cb8579eb275daae) (l 0x81b471bc02723a3ac91a053540462ad2e89ac86a3e356c9575604a41671b005290010b8dec4546534af0d40656b798c1330b942fdc911f15abb0f9144797fc2072d7740014733d489253cb7b0410490f28654144e041668ea3b22fb1f086ae243334d14e058c94d2560eafe556b7fa1061a6a834c814b37403cbaa0054815b84 0xf8dea233c252a294546304288bd2525906094894488b4041a255d30405358054905e59258c6a506094882b6cbb4500c0047677358c1361aea95c4bd05942924a57d9a58e0442dd923e30ca47ce2ce6fb593ac1d4e3672e8579eac15d72b8d4bebf7426b16dda0006cd821286918465e554480026258cc06443477d2b615b9784 0x32f51658a0024d3ac365d5c6f57e6f330a5bb3fd5aae56b0b538f50ba95e9aecd5cea820009996289b30f96cc387d818a0012cba61962818e012621b5740d828cca56cbc369180305b75a64650d232daf631a999569f313400290b1c8d6a7a5a808c5fee55e4fa6a3e21aecad772bb6500c064132610c5c02d8cbad5b80b7e19 0x1f626526c4036245141f294c38014908e62a0851d774bb65842ffd7c243e6e41611011195adf4000e4ca2354b3854d2abe411a90d7437d71bc0065ca59b9d7aab2d5dc2edd4317009029ddab2175ea4e2015f6018428e91206911a83c838840fe488942252ce091dd2ee5770bb75daaeb94aaf8e408436d0d3453d92acb54b37 0x54be0548e611a0dc4ed27d490e0570a81cee959c10351c73f2edd43fd2915a9f7ebbd5de2b31766a20ed84bad458decacc569e708a03228e85bc685449ecda0371660ae95ebacbd69a704a0127f49c1c1b2514982cea796dacbd7acb2e5a61c0aef14f6a003ba54b5a0a9703f2830d572d5eaaed15d2ad98c4fb0685c0ac12fa 0x621a1091979541470417fa4a0783401f0f6868e02a82140494cfc218d856c2949770d0cfd5ba254a002973385774a92f318206912f8f5da500994110269131ef12067040d29171bde6861e81a072a5bcd7f1fd5604049c1c03370a4c1671293594a41838fe8e04f2102858b9b921c0a2069e1598dd2912e02288550b00854fea 0xc600182adc2f114104ae4696ef28bbd365f4198da48047b39b2cb96ac772a546ed5c5f6c5bd879a18792a66bf824a405581c0063bb53fa8bfd804ba29066e20b0bbb2c9a0a22ed94a09782aef5eeacd56a6710a01f07b7549386a073acf0157329b0e0b185413a2cd9b06187b5966e1c6a093c15092a5edac705cd064540bdde 0x146c11b58309748974ba2ba4bf81aa1055dd8f90a564cc726e24873a834a814a1c25e02b382369a1e845dea88bab538148afbc3511f45ed229f8aad25dcad9c9fd782af15efacdd6aa714a0925822f77ac86842465b5ec14763d77d66ea155012cc650148f78e37f055a2b662f0567384a22e830807de59b2d50e25446d7812) (l 0xb1512eecc3f2800a09f38be35bc49409d982a6d50540d46a61a18f346dc2b6732b9d5c8bc0511b443225e50019deb8f3d445de1a5869e021f02f6738598295034f6ed6b040776c592eb6c20b6b3a28894af31f2cb0a8132aeec1a6600749306aa386524e1a58a8002443e60a540c8c00468018d6080eff94b9b921ccae75722f 0x7385031f80a236f85a6903488fbbd5117407797579806e2ffb0002f0258c0130542a7b8858c980c9d8f434b7a8f8140e5c2c54a34f2618f5ee22a660005152940022165e05ece70b3050b18068544c584e8f664c3b76b58203bf01446ddea88bb79b2d4949c5f4d278228b40cc000a2a385a5ccf05d103518e1015261bb5a670 0x37032508c686832a813450d4c9f468024816eb67b8e2a893a5b20af1a005bad18ba2e19ae671a8f54a92d1490e75e2ab06ec709489710f8ca855e22f81454f714c9930193b1e8696f02ce17d466370b152b492618f5ee22a660005152940022165d9cc15b0613acd24c7b76b58203bf8140693261504e9b1efd24c7b76b58261 0x4d008618b744e540a7b875afad0beca150847e43156cb9d6b2a43d4b4429483fc316e89ca818c9044248b96c2059cd543ab8be9021ffc951435e0a61317fbbd79cbca5b8163396a27eac90c160e832a204cdae772649015b478401809005b5241a00435f25f2a6090d930f89971ed05941eaa6109635971d244ed37061974805 0x588d9b4314b9615214e2325323931b818ac06e83602a4a1432f172c0030c5ba272a012922814a1cd5e62f25450d7829a1e8854cd0ff309717c50a36108240fd535450a02235322791a8100cce57b802975afad0beca150847e5240c5488491840b39aa7421d5c5fd6b92e6780c4210481faa6a8a140446865020194bb9b2e14a 0x90516eaf11514bc85143474f7e28d3bea5a12d80dc8e55451d14b428796bcc5e6af3979ebd056cf8b88088548b961a1a18b624e55409a480a453f912d5864eb127ca72a47405b862972c5cf0d4c2a489c464a647f2382579570360e80650c5465e2e7a4c9ca800804a26924a1cd5e62f25450d7829a1e885f3176a816e72a353 0xb9c30f10995424045400531669ad71b5be69284a1328a2713d1b70bd82f68e78a17ad7b3a1aced4841232ab228005316cd24c7b8ca05bb1901ddd6a91f2485b70a617350d4ba6b19fdae32c510d95b4d8c86924d6da86a5d358cf195b4e0f2a85368c104794bc42116fc5c3256c6c78586238be895bccc662ff783408eb00904 0x786282c623a250ba6fda8302c64bd844a35b0d5ccfb8d942e681a33bdd6b064daf249f438245cf5e525ec2052cdb5e60b2881c6fd77ae012b2df8fc6bccc64d8ff5af674359daa4832b4404a229dc65b192ea31901dda4a12b6c152c510d85d308d5b56d758348c232f2a82e681a17bb1ebee4841f04810a9ed0fd53d454b6e6) (l 0x25baae57daf5acfaa7a5d0288888165ccc3357c96a034d33e8a1c0b3c5e130d4db6117f35e21671bcbef5e194f26ea8e55d02026286cf8a6bb824b00110cf43455bd89483d58c4a1c6f1f050430d49abfd097a1dec5ffaa22ccd6240325c1aaa19ea76930667060a632b5bfad540311346006be0611086286b3b52cfe8464e2e 0xb5d6d4cac850210c19b6e8e051d5c2810da5df9c5a423c0029af2a87ac015039a0a7c88442260c5a6343552d9408451dec90206fd4200a7582200a822d5ea040188cef582ebab03eb4c39bcbcc26c3ae1716a44f32b475d6a168e78182a685fc1eeb8d773141717c131b74d64d0f14060d06b4401337330135b66642ae16786a 0xc6043697fac26e7abc026e3aa0281b0e87c6e19981d13822b34eaebf651c9191421630c5c6c6019c3a1d1388123f2b30885857ecbf95722925e055e6568e4444d1cf2eb12b6dfbdafac81c65a810033af77a52dd58acf49988744e08cb0ac091f96e3f3283026ef309b0e2a6c290a3bbf2d54e45f00209b7687af856d868aa5d 0x41d5c6a70271455edae25fa941cd02176a5873511556780013faadd5b663d264aa70462cdf6e571a824f585da9c4d030c7590adb7060cb75b50f4996a9c118041f57c2b5e542044fe280220283ac2951553802a62b662230bbe6e3c4d639853ebf2a443814b91492f88c23c8fdad6aab75eb23d20a196a9c1159187e5011b0ad 0x4f058f269cd55785fe41ef9841874a8444a809358261c6c38208becc20182b3cf3f956e5b7afc4717c07d15f453db228a1ef596280088027e95bdfd78058c4dc730154050361d3255b861d138232b2a3b28400dab1b31f85f72cad4da4b2ed7d86c6a81346c3a4cfb901d138232048fea02ed89598fba8c7bed5952ff11017f5 0x4050c59aba52b0d0156280c35542904152946b60554a52ebab02f2361c0c717d3862b00901905101191050f8aa35455d972ff9440147459d0c5c13381343c084d24731cb473d02741842fe10b550a70091c5e3076f1cacd4296dcf2e10e8461f92a177c1169f4dc628012083cf3fc5663f2adcb6f5f889a76c0daff66d2e13b9 0x3928126a728880c0454b940f6d65c2ae2d7d67e2a336889eb5f32eb5eb8b95c52b5360e1937188286828ad0e845646571504a7d6cf5c52eb24d1a849a0a9c118835110d97b32dc6bf569dbfc2c2cf02b4440459496b071a9b0edd5d7216accb39ba1638dcc0c169910a2dc5f96a810200a3a2cee715430cddd2a28033ffc5004 0xf4229a5ead75c82fc9698afb5da242dba5d89c118845073e0a2e261800280349660cfac6200a5a261c4c495449bb654a9c17f505389880069ca1152e503db1971ebf1519b7f8880bfaa18ae8538138f02e25fbd40860a961cdd716940c6783c198ae8500b4127aeaba5450147733067cd340dba6892a894312a5456de21262f0))
(n (l 0xe0cf576af515faa586a2afaa6117550eb3c1e182164c7a53649c38872222fb4d4ee72720135d8aed5ea2986147839765f928c0800280802a69cc95bcddf3296316085e73010112d5d878b3ed85b042f38b263d2d20067dd132fac863bb2849a4b660e89c11968542adc76d5073e2a2f261800ec5143a6a0e353510053d2cce46 0xd17599082866f38bd6bb2a06f1b0c8fc1f0280ebb329bd7e8aec2f5aa00a19bc61f0e2b405f649830c0fa50c7cb3b9f86d6102cc4e9925e461b888009a00e82975c862e3981fa10e882e1221c6fd5413782e554ec62eaa24ddb2b94e0c22829c4c59458b2a8924dcad538306a425e4f26b04228fd5b13095b5126117550eb3c1 0x45d8a0443600a9ba649ba32b1a551286258a8bdbcc3e0024dea60011407bc6ae4d7e672ea376814818ff489868781c85fc256b8dff621427820d3b1b3bd5aaa040e608684cb150685ef1c5774a02ed1c3b72b886e584598465b1512b719860e26ac2634dcbd50a3128debbe6c5d89a75b514dc2335ca8955901a40899ae9947a 0xb1f67148bf252bd216bb838172ab995039041130d0f2f9b4c049ccc2fe1335c6f20b00916f4f448c70b15929c047f26bc6979850d0e8ac54deb17bd405705dd1acae2611661188c54d58006dca1c683989987c228187da22e8048c0f25cbafdd43ad14dd3041ab28089b1a050199b2e001141601ed9cb945cbafe546ed02140c 0xd36e0b103e013bd9366dc1c6adef7809b518f4d0fad0e060c90a246a6144bd16776ebba5dda8d9d7d7404da57112e92ae230cad1ca8a26ac0220e2759bececa81887a1a00c97dc4a51963026ed4877a285ec80dccaf5d7f2a29ba62f40435855d2a5bc08f6894808e00299c28cdc1675e90b50012a1a0b995fda818a0623efa9 0xa4574119b554ce86b30a126fe15a34f28a66db51a18f596beb2c159c2ee19f00dddd2bd0e4571a8c8cbd404b9969e524174fbc092480fa5c6f01340ab31826762398ffa406f7882da1938255eda6fd0b418b369537618f8bc6ac2cb161ea002d05fdacdd32d42dd6f99a4ad052f180ad95a9cc8e63ee827bfe5362882fa25e4 0x300beb89451800a01319428d92b7ec785a224e1988bb2b6c9cdfb3194005008c0d8ac37e336949f69530def96b594d6427352a043d9674a40ed111e14c01a09ae949d2c320c793070099502de63108d9199082866f3824665ac323f2b31f02809d868e1f228ca47533f086369b5e2015a0468297708cdadf7062ef556d2bb922 0x7d4249207e2a1a491b1c47c0d028b529d965386ad637c701bc37e268ed196902ed4af65962868087badf99c4a55774f25a9564652c4a09b9c2996954f10b1b59630c5d32d7c87c0a3dc8f2abfb38db873952cc06fba2801845095c6a4574118f85071336ffb32a12efe57aea9f514c17d0d1c1a898e3380080c9f8b115386f4b) (l 0xaacaea91ba1a6cc75b528033d04b4083a1aeb9d5702b7cc041cd642acf50b0e848da7c13f44c8b4ab270819f020fc4fe73c9e8ae557c28fbbe22453e0551374fbc09225f92000198cf447320f484d06b43a447d40e5caf29311393e56b2e45401d6c2821b9d49a52800318050067c005a440c08f8a938f75e49a1ac2297d665a 0x47fd06b573f4a843a242818188248348a69d402ee20800e1166601a04466809981dab988ceb19f50d4144a67977257e24919c287c300fca685ae0c0662a0147cd60f6a1a86de441d0c5c47001009282ea298add00e0fbb005f3a919a06eae6e0317ede183fa462662238b51bd82dae14605c14ccb2c7284e50d6cbd2150c984c 0x1a50cdf62bb25001a42815de91b5f2058939690b4cc57d05902f750a055cda80483c820b86253560996ccc0cea71d60141568a2564bff2f20b400c60d80004c0bc3b0019d021b12bf56c0453a669d400ea61139fa5013406d0e77124a30cba86a3733860720d60521ced85408c201048c1413343fdc3101f1ab02501bc8ed03f 0x722ea97fea8a88460b30adeaca014db62b48e3573af90293ab530be0271ab8565c0fb6d4a025a451fae69275c0aee38da95c0e9702de42acea98be1659c287ba003b45207439dd52d2940ddd9acf565c11d9c4b3d721d1547aa0249d76894bfe6f204f7186d0b2e4d946ee4e9939e1ea901404b44bb3b6cdd355ba243a2286fb 0xcd6625e837f49940675ea233dbd443d1bd9d0ad0566b7a27abb85a628dcce1d0d5e8da1b67e539d30b72bc0421edbd67add0ad0566b7a27aa0522278b1010ee140e75aa0560c686943ed101e9ea29825baf501bc0c422d21b4105c6707930c5ed0910b11694890b05edc139aa20140be5e709960f2cf835e969384457dc14e8 0x86af3572841ca1159c0fa82aa0893350f04a93287f8f9a1668bc804887b4f2d98059c4e0f3ed541b4b6f86036d1c047899320649db575870084a82293e168903f6000fe8f342059f06dd0b0b4705800293d0a9d8b72546fc97d06341c5cce898a81ba19fc2d402670823d01175aa27de049241e4399644a145285282e51d4abd 0x2a18bee4a557e1c6f20b38b1ea00204025e0b5517c26b1d4571480b04018b38031e278c56a1c8a1268c1c752cc2cc4c52a7a2e29240e85541618a00393532ba12c8a987a14224317c46e0c06219e16a815b9a95826527c991e71971eae01e71e26d03fbe243149c98d1bf105dc3cc2b98a2050796e99ced60197440774b230a4 0xeab84d945e427aaeb10651b1f6a6662840e01e70c52700870d3adcc22f48c4a1101ccc9fa826140390e526b72a7bc41ea1253cb3ea0aa8224cc2dd181c1aba69c58e273812847b220e6fa52fa7ea83003422f0261c1d6e1aba7211925ab4544cbc49c4ef852cd8b5818df8c62d093460e098e341b439b29295349d8a58f59634) (l 0xace0cb400c3815005d87ad957214c95c5414d1234080819ea76570998a6cbac3d52853ac127cf23cc2e614be12fb544d2e48a798c30d105e22a14efe1419f19974c64d01140c0640a550c80b2ae8400e731aa504e0040c95d613beb990038207013c6c6aeb05050d4003747e1ab3e4e2f902153d70070b8c0e78af2110fac959 0x534c31de021276eab3d6ee576292d50d4164b2b7ea22392d5255e0a2631fbfe4244eb5d44ed28208baa91ba233ae59e7555d59da2831a226919a14304000a814c16640030e002732b6be06f4f303285ab4971590dc369ba891a50eed6db572110a8fc503269142a8751278f3685ae41042215debe0204551466d0cdc2c990f22 0x35d4e1067c0240840e5030411c1051bd1fb000e0009c0e392a3c690d62abfc5bc2899a37b3c55deab9679d6177241bd23f5504f58a08200042ad70e28a166fed4730cf4a4d067c08d0474968b2a8ca0bed2651d5546e6cfae715d3d120ab6ac4f3a72a0656c40021c5cd760fb08a7e8c82a196895a15e921b135fd2e89053b72 0x3ceac4f3a78a1a6931bd5619b34850388ce1f1a644500380055df04f404479dc12d4cc10e13e6d8328e8fc3715db1ed1a4f7896b2ea90b4f50674429ac872c33642aff27b2a997c8ecaf695a4652f1c940002a5500193b618c2c93deecf2e80c838e0c736605b00dbdd1f86acf83819be2d62cbfd546fca2d08f42ed5cd131cc 0x532f4a9310298ad988748ac4f2800d28004382841b9ff21be8a009c617fea166853a156ff493db263706e580d04a1ca2c823de01bda8b9581e6fa0a26906fe78abc9496a90bc55bf24b4845d528240030b9764b820c7a349ef65d6608e6f76b2887299a945a256c8671893a60f6a95d3053fa33cc2ddde9247492dc803854114 0x62ee18272051410ff011531343cacd0b745ea422142092e45e0217a15f706b3d6b853c0c26812c7147064eb8f280baa43bd5db98e144a734b8419f003c1832c99357f287ba22339cd0406a05600ac3c1b8f131ca3482069e268d9f6080016be3141f26b1dcbc4950ac8d24facf1001438d0ab51af372911a15eff8e6d53e458e 0x7340c79094c6c1c380e6a303194c6c03fd08bb058ef4aa8133e6621d2a514cb518cfb985a4d20431d291c32d6cf44a0a7814b292c9895761c6f10b208168202b7b7440a804c21684039c80b9ce270408150099909f0423b856bdb1bd28c2e4c01484c0cb433d3cc3071b598ad6066223020d133572a74558dc570d340ea1fe8 0x661734a8af088dd50836d6be326a1169c3187d04581ae2542d6f8a1668bac9cf51276a2c084a4d46fc828aceea80cce71e5dcc002ab7a4aa1b67a25293c08b1a91fae2b371590820bb102bb6726fcb22f6e168dc000a4f5c2c4d02e0ab04530d8706022c6a88119de51334235ca955b9f51a75c570cde3eacc47554fa077421d) (l 0x6a620938c8c0aed94dfd425d15f408009577cc46f818ea81d43fd229c38d01f503067c73d86aee1398061b6b1d588a22043a0e6845c656bc39a2b0749346af314a2eb19530f8bb7045812ea94ee7c4f30a19f691635860c1040d5dad156cc2e6944430fb26b04581ac2d285e914d1759049d0210cfb48b1ac30608206aed68ab 0x991aaa4b8ae0521720c2260e60222169149595e6f9464136d8946e6d41c22988c24727dce05001a3ad49448e702f114f5edbd21d814337e72cb1d653a2ed1583b22ee8f15427d14f49bd7f2893c26f2c14a80798d286da156b067451c5877d2177830e0502a017d0974088d2f2138bca852b0c3e8c2c11604baa53b9e3ca9d 0xae6e2bc9140bd1cc43d23130c77d6cd54419f0010110190690c12b374af28c96354947a07f91eaaa51d578a9555acf0565c90e5e951b1068cfc4216848ee7001d02e6d60349930e44b2355490c7fb407028d000beb70652806282a4915e11e955c662cfb56afc49fb186d085dd3b4580c300344a0e118300d9a11eaf1588a775 0x20e59a52a0541e1568a38b0f7a44e968018702823d0e5a41764541c5e562cf0566856e4834872e12a2771394197743b9dc4e00acbe9562805c0072bbfae5003e848a7ed03cd24b400a07bb07ac5d8c006552d556c4a4d7ca561e0e33167dac57e24fd8c3684aac1b736e8773f680e053a38f001a351406dd2274f0be1961a18e 0x5710c7828faa53a839446d532c603e34170ac2d62221c994e8e88c0f2a950007a009182861220c787c0a3ea94cadbf9f8a6621280c815e2035445d05a927a443a690c5c611b1d495dd5af703f5186ddd0e418e869d8954ff828a58772ba54d2fb4bba564200a785dc2de8c1877bcb3c9527f40014029d07042d6b210acb208bb 0xb1f11bedaac61d02d0958f71e2081a7c212514d665701e2011562e9d7cea224304ceac8810b181f6879a7a210504e56a096811a9ddee24aa74744606decf657baa60e097d00e4ca7474460699619795260e002a6635971c01559a68dc144f892a4004449f58a7a801272319dc2f5495d107443d3b92cb41ea23e82728503f453 0x26a91c763f2c8b101784a1b4542dc1952f69a21037d0d74be83cd16a060030911ca18eb457a93152df77248a71101399285bb218d3a0ceee5540eeaa3039c2eb028e6c444ff593aca9652a59fc01472e5b9dc2a81dd552857fae7d050b058bab8dda75b75eaa942bfd73e8c0001d1a835cc1417d13f62ef08e32bb7f5709a53c 0xbc322c02087c0a2b36bab69574b9981498ad783d5849c81550189c77bbeac2b3aac707c2c020ad314daeada5dcaad3f177810ae5b09b6514f457d449130c4d10a860e53eb265e6a0ffbf5030a9d601229c59d04e74a10e9a1e296b79610835650597e5409428e7cda3615c4a724b15a6ab81987a1c93f4d353aad52549409507) (l 0x11715c54d08f45bd2f10b9ef2c2a1d6ea16d9668a0444662f37d48688aab487ac45771693a8008358100f2012f9f99b8740fe5a00630048444cd670a04285ea6444e1666ac740972f5391aea1d724589a880903c138de0233950200a4064000215cb221842f212f44fd44910a862e62b110f561272055406275f55e6ceab1cc2 0xcd315f62ced4080810ddef54aa660ddf1060d0a571f9340a3eeaba5852850e3f2f1412ccc50d107091d9aedd564f4b113d8b3b5bfa811244745b936e3c142602994858d6014dc268297dc78827e89ba8b218b8cfa444257ea2bce72566d952a7569f0890999d2ee6a560017da527983bc75e0a914e55e826687b8619b8a73c56 0x713703e44b3b5023389f6b0ac7087c0a178a0d350040deed14563b8ce412b6ea862e0e236dfd7804f56e0f3c9b9b6e5c3e2f141a6a02cb426563130c6d6eadc6183918d55dba94661867d4854950b4147dd65ea3c41af2c9b75183570110cc98aced6fea040389c8257747a862046a0742d614a142f1616824633079d72fa598 0xa324571ba10bc35eaab5a9111edd3559a2a30e235d55355e1ade118373f0b53001862ef0599d290883178ea5cea75835914fe9c8548c1b28d17d8ac9dfd40840d7098ab714e408914b652a0c4b145a9baa5c4018c012025cd5478a2c46d99494aba8873699acc966ab8a4a1624438461eeb975ac5a6185f0ae16a1b30f814375 0x4d8592187da39e999a013baf09942508db5667176454112a5068c14a40018eca849d5ae512338aa86694e5446a62f820831786440d229e6ca01b077a1e6846093218e7a666c1977294efdd58c6edd3a0aa61527521352a2ef59a969aa35a850957dbdd180bd4e5d509b2b715529c8624b4b400c60dcf946b36524597ca600d00 0x2a0ca3a30f1ba458ca46af4d5a68842ef447df22f894c48bcdf4ceebed5fa290968d5e8dd98376b123cdcad43fd11b7b2b71562995286ec9a508c047b8bd85b82b10bd1755011869e8ca31b5c35e12f9de10fa00f846d492b994a4d0930a8f2836eafac2106bb3b5d4c00540117738b3a5000139e2b08914e21be64341056550 0x3d059f93100c8b10908e5fb298917ba4978e8c4c5075542d421399c38ca01391cbd4569a21074d3122f762ef40c94d1338f2b147d945888484ac888c7e11fbd4bca8016c48f772d5f0af197b6a3a69a1e675ea2756f2a11cb9df58ea8a7db541fe430cdf807caa425715f0abe35f22891a042b578a1460d3190e1639ddbb50a2 0x86fc0bbe292f74337a6a96a8583a264eb49216244b8f469560eba85ed58caa62d2a8f3a7b744500c895440b095a5a472bd02c5b35120bcd3122f7518700140c94d00924f4044a2b7351e37dead2605448eaacf5aa17b544e684ad2d308d905ddd9ae828aa77c6560540651ca2c5b3512308a6245eea30fa850757a04e684ad2d) (l 0x6a4e71a5a02b53c944915520e4d2a7f0566a408102b6b52c0469c5599412f9fa8013341250544075ac654afd0eaa65250f04c1e4621c8159af4aa9753a1e80e383ad24b8428cab85c0d65aad8b735053811ede1b77e1ebb6ace5b714b540d61084ce262002a5d438eecac11e74058db54f560e1824a32bdf58eaa0ff218e9af9 0xc567fa8418954e4a0f2c8e47025a858ed445428622c661620d7f4594ae19684a686b21061ce270b9c107cd5390914a881432379d5883672d400476bcaa330a378ef5aa63e9230c0102b68aba2a504c12fe42965a3169183769c86878c0e35e72a0ff998a6b166521e2012e1d0d42ad49d9a09904b8568a915524a9616b7aa1d7 0x6c00953dc1d35bf8e5c0ca0b5465d6618b7c57d1735d816359ee0827a95c727b79e952ff72e46434a950660e4b6f2ca13419301019848efad82c519365caa0725bbca60509856a1255d2b205a00630070c5586b0a396a11251541530348a788a850a16c45e429a1f375391a4a2008a8f53233424633a0a9248118984d50323f5 0xf6cd42f9cbd1506ba62867a35eb48901445a4ab44875ccd55c8d0200013ed935f015ca69eaa88d659ce90a4050d46304b332a3a4accd43ac8aa54a285e4501924f45ab0030e02406ba52863a34e915e086fd4b7d681deda0cbbd7351f244ae46810192c9c4400a59e85e435bb820c9f23239adf669001da1de992c9028a89389 0x4115d9a9314b04d585517a0228aafad41ea43e9794cad007cce938a62591f8d453c9a8c4fa49417e6a2b6997bce2d53be71452a000201b00489da687ea65ee80c84626ea0fe336d394ded14b643217435d0e296a516d1d7aab7c6285c941975e2b065560484554a5a02d105141074e577beb1a9ba8193754030e0006201935c6 0xb177ad2e3850a064d4f28d8a0231e914e040cfa09825ed9f4d7aca6069a1e83f834866eb57d4540241e470d3991616b90eb9caab91a0400627dbe1af19542e729a68b43585a04b18d702b28aad459a186a9f6c208d386b39550b9709a2875d154ac511acadc5680dae53549e73a7a97da2c5a72848fa560f2310dac408bd6b19 0x59342336f885ff9d53616267d3b95e2bd05b83d0b7e48031594360c38144145eac01f130107c4049df7880851dc2b33231b581b2ec0205f6cd08cdbbeb5e064318ac1874b9190c5448149c50740c2f56b632800fe3826192c9c5780a59e85e4187f887fb9f2080ea9c0b9d7704cc8c79806c995935bb0083a629e66316cd08cd 0x62d0b54452abb92a0739bda8ebfc09a3794650a00cda82c409c8796300f9aee578af4140c728bb63814600e14abdca1cbf11461d84ac0b59c4296c84a64ce34a818720516d79d2d826060e2e70414e5356a1e278a2957b95f8c3b095816820a8b0e59b81c931a932f8b38852cf40d182b2f29314eaa13151336c5b4b6098183b) (l 0x316866e3368008014f5091f6a08306606e4621826b557a512f620251bc0cbb62b3244133984831709dab54319897a53ea08c50dec119f41341fcb2f60a0229e511b454d157488d0e1c0b4f5a20a28067b2bb1c4664f010811a994553d7b2a306c6f15e8281064f04681c3559a6723990b44a42f08105f02273156400137e60d8 0x152d50e9d403895f8a1c048ec5505ec28e5c194648a2a8404065198600751453229c9f67f3ad2e60e8e638e8d5bda6ed6a4a1ceb609a1ea17289ca23287daa431e152811756e5b1513f6ecb7b52237b05eac16430e83a4e2972ef2c712c994b80a88328d9f04140af10125c0b33231b58364d086ca808103852ff45aa31ea21c 0x4fc6b0515515d2a25b89076eac22d276276d5a0b9ca61873c00769816d92453c67d851cc72da9a875b235066dc8bbbd85e8a92811e460c328bd6c4a974152fa0fa3fad8d01938d4b5d2d0030e3b0aec506541420e1cb91aa32451545158805aae62817a07e889c000ad01abbf51500062bd4514c8a7883a2b724a97aa50a0711 0x13baa50e873d816e27d0d13d38534100093967d2f90e5c143554a1d0e7b02d07f0004abda66651e46453804b96c0220e65944c0cdc604730191d346ddaaa879a70e8c5ab99dcb95ca330dac101452cd4756d2a3b3b58ea2a5242dac4ee2d5143bdc0b1cf5ba9c4aa2b419182ca95641e8bd9977a018c01c706120401cb278d47 0xd3a2052d022d915000d894c606cd14b6ac832305956ac817ba01849b55c6052da3a551a29bca4ea8a00770b6c914e2a6848000e7ab54022db2e37df9455d34b4d0f512895a2c68b3a4669cbb44391764305944ac82a5173a018c01c13d3481435d410b7e61afda0a1adbc55168a1cb0409e30008e5cdd408414619693a523cbb 0x3074b400c60e0c240d18a9b4a955bf7461e0528aeaad5d688a32552e3eaae952556b12957e03661c20a2f08b00a9c37220d8f0d98287e22c223588d2450d8b9c0ab3f3fa8b199860038759519b573ed3bcadf2453991a38e881a0120220e098398f1a2d401f71907d4054243a0007059b41cc76d6e910f23f0ab70e30366ed54 0xc0a41c130ebd1b35730cdc126bea3be88da398348fda8120823a32c74169480017290d186e335c18048b1708d1d456428dc6ce887ac55f1295424068607356f08b37f69606824581cb64117c2adc3ada885b91b84e2d634810b9c0ab3cc50945600191a12a22af83cc21a03290a5f42d4af5372977b5955a3df2bfe5e43e97b3 0x65e8a980ab14f3632833aa3f38558abea4280d1c0f32992aa30f32f457b6ade510aa055a288dba8eda746013d00bca744d5f99011f32f454c0558bdb58200651b72822a37b8a65bf99011e8a974980ab14067b6b59a0fe08451790544c0a8882e74c9d363c8c2ca81fbe12042000bd4dcd039d0ae8150330cb2d72d823729229) (l 0x6c4342c2b55ab076d142b5a0313734fcf11931f7fc824f2000bd002710a2fe81c9a1e30e8c7a77ebd14a55468c2a20ad344936c8156162a0ac52cf5528b5d30f4b400c6051db4e8c027a65280bca437cceffce63180e152f91a1cbeb62b2146e3f7ca8dee2996fe66b8301bea5f234397df6590a371fbe83fec05e3e1a2ffe 0xdfc22937a71ea143370b1030110311fb409d02f46ed38b4e3d0390a92112104830a7a00040ad7ebfd282296a56b2658426e250587ac5aaf4001a82809aea34d461ba4c915b8a1087adcce16a7419ca9d0f0401eb209e49965882046aad53cfe8a4220550811d9013477d36f40044cb60b835121aada4a08562987a30000aa016 0x70f4d511cbf85f293d4f45b1440e9a703ea8f16af2b99d80e90b90a23d1a98a58b165dd288ad5a25ad2d4b548caf45291082417cfe97f6a144b45fc29854b548424b12054b1653cf74a22b56896b4b52d5641c4f46dc6e6bd00a420405d08ca4fcca8994109e8009963b2b4a49e5e842091fa5fda97cad140040a420405d08c7 0x68a0070a1150a10e9d405581c04841e865789594b0d2ebfc309670a89b8214d52c6b806e32e70fcf64a9008a114e040ffa3f6905a043dc5040ccdf6a0a270b4d6c8166c731f7dc6f317db3f7ab8bfac5011ef297fa0d66ee99da66ead7ee1db549e4c0d18b02923351e5e66bc2b114c200684e83814002792bac434e943a4f5c 0x60103fedb814051a563a954a6015b72d74bd652eaa93c0bb292dc15e8a06ddf8106ad574a72c9a073cabe855239ac1b0081ff5340a35d4b5124c6ae1576ac3b0406b51b5d8252288ca506975f795d075e4c2ca0c85708106391a6a90a544f894064ae6e702c5d83f3fcaa040ffa3f6905ac95021203b8a08199a6de997a3d682 0xde0b32f801e32dbcaa8d6225b14828382b02ad01a6c0a0638902c4a5f6824fac51ccccd33b580a17eb67ef50cdcddd33764487a835b8be367b57a17b4aa4f292c0bb0403b70ecc657065a3afc151da1220a00820347fd20107b41ddb62fb94127180e426761cabc514f56b1f57e70541765279496a6b080dc876e1d9832fd0a3 0x7387e7c78c85612801005c6e45666002b26d400588a414ce18178161dda10a50fea28b535840ba5b50d5a4d7082b1e2be55249c3ae1b252d82052a702fc612e71720d4158b618d579415ce22842fc986c4c4567380e52b9cde59033e5c232d8748ac7359e2be552577ceafe5696493a35e06c32cf346dc0240820f47fd1fb481 0x3bc4860127a9444372ecd768a493c260a2e1dc9459d0213875b3fa28387e6a50be0830ca2f2c90efd60554bb1a4f2c40f73e65009881ec68814b9a2ad057a9592841336e0adf80bb6ad4648b76e25bc391105260040ffa6e5f248878948c0af590ab5526760ca36e8471c589798ae73149ac430408751b44ab040b63811a41d3))
(n (l 0x98b183848aab116c8001b3280cc146953bd6eca2eefc57aa6801d383822a5516a880baa8b9a6a6d60da55a05c042a98b3628d7548a2118d6855c03016b0e1b9a8b5bf00efd61516a64280080d40d4b40e13c09b6e2a14ea97da4401210057a65f5f0d8470cf359d6ac401e682e032f8c967f2a97c557510013a4410057a022a5 0x9f6d498d0d1b10c2a3ea1e3438bec33340e4c468075f3e3404a07bff4c5d27cda053a74aeb100483ae9dd49adbda8c5a5968e1a3fec04840d95519892672b86d66f2dcb11f2439e0c002d0d74df6e77125b8164cef2d74892835f703c4858e3a16e4a012baec125b38298ccc5179a06abd5184a209ecf417b42437f439655020 0x29e66a2e8576fcb581d0aa090a10b382896025658d4e21210f0dc27450411a53d78ca99c7745bf3a0465b93e7eb536a467c0e4cdd041e72133f3c1036f433d091c6ffa2c955b0a0930f51e48eba36e0e20da76e803a18fb67fe53af508d227573df2906687ef5604433726f494d4f170c1c413be28c7a1423c6999b883252806 0x2e2dc0604f2f6a220148a5888092843fdd52c1db9340a037d7cad80e4d329457699a5822eaa8fcb74270242fb210a4eb289603c67c563682035af92f18175f154b2c3e8ae925f9c92ee92080d6a36b8c625be4a174964a664eff8aa4e663121258e65c253d7451dd3a0105b9469dc21331fbab43894fad4b77039337587e0415 0xd0407751a5b9289d057f150404a5c6f87a072c05f0b4b8f2249fe8a6cfad80b466739fd26450d2587ad220714be7c0cbe1b0eeeb4b740a8beea635367df64306c0e4b10200d74388cac717f6ae7b37d618a8438501be9d3af650cb1dbbeea28f12dd1c3bc545f8acee10201d9850e9a24d0280df5f2bb9719b257caa79ae16b5 0x25110b5d6a552870186931598bb20c542d75a8600e0024f0a4938a6023b183911993ca9a0667ef04c1343629acca5cc156b061d5cb93a0c1fb76018cd292ba4b6935b40070a0179014f9540f798080f5a820e37db140666c286bb7c0d8c75652ba17012150ca55550a032ca0650d84ae92da4ce810e26e37a583b764d269c253 0x11218335a02bb8b444e63ceec91192801b735418832091a4b7b50cf4cd680aee2ce6180f3a12030d0378785811249f536528f7ac958834d479dbdad05049dc526b5b0a0a309968d854f030dbda8ebe19eb4d68280864ca74e8f3a18bf05cd6781ee0036e4b547ce80d74cbac475eb8dfa550074d0f64a8e3a3fe901a59ea19bb 0xd50e035d282bf949c0ef5009a0adc0220ef40a5faae27860301c9a00391c18924e0e2a6819a7a36135ad04dc509a122ee2180a03bd7d286bbfb57c01c00945fb80b202384244143e5404492767a9e3a02e9dfab164193fb062687f05544424413ccc531490cdc06700a33e833e1832c3314ace08076632b81cafca32ebf1438d) (l 0x394a871c18a0366840e00d9119d5460d2c02bb39ac19b133c0372e5040e01fdd8d58451af5c3f71021e2b35844ebca0a20ca3d2b1c4832e357d9490943fea97dc686e0d46ad745a0eb3c158002e87030d0836555c2073408a0821ab355533cc14d34f497d31112a8c0849a7de8fba045043355531d74d3d203484d87a811410c 0x8f287ff50075c89708688ac24ba16a023a20d100c9a9aa93be8012da53634ac5c235100791a616b021c22fd2ee143002a3605050ffea00eb089882220d475f87a071f04928f214398b689e929ab9f2551c73db483e4294daa9209e1d46ed6cc2302761a518e1dd820fcadb5635389ca3905642570ca36e919dc1b059451406bb 0x5f4c42914ebf550d8eb222267a1e1bff57c01cb0c0049ebe6a0cf74d0d5abee206f1d6daa4e57af94df1c82b216a022fa0a1c485882f5800959ca42946ac90bfea5f71b3ea45b0e5335355270a200a043845c2743d42d62acbee831113548784644075f44f494d5ccf8de4ac66287f15c4a07bb472e5e0f9ac6c6a1d2fd2b88e 0x62466b99682b1cafa05954ded22749a1e8706e99869080dc0c1e4b8e51d76285c0a072fa030054b6299000e35474d20cacd2af4a9d29f4a6d6623899e21f271ac998e5bd67352af718a39e99bd785d50301009faed58d280ec03bcba60a8048b5b26de56a3b08ac8a220a054fa6254832a76f0b6352d500c50baa337820bc3ce 0xb8d4e1d00f700c077e6a3b08ac8a2bc02a7d0144e1d10ab82b591a532d43b63d74144b400c381400a45ad4a702110ab82b591a532d43b63d74144b400c381400a40c45ae5373a886afb8e6c92e1a2039879115c75f471c52db33fb4d8a1181ee082096906e2ff87d1547349dd5cc3373ff4afd5911410794375c3c828efa2231 0xd1737f4202b3b85678aa9cdd058f21479c89c4f9209100901754304cd9f13b40f7e92924ec5607e8c0b0118d1cdd7a398aca542358ba5170a1a4bd6a652639d470e002a8d1075a808b380e153a556959b5e17939d40e62ca73456068dc808da283ad66ea10380364e55e41a82b2bc0879cebac030a26054134fa63d42805184a 0xd56076c3bf0109eba286e0018ebe1c0009265e5414242e7571a91ba19714da17501bf16b5caac2375543876feb0651354142205d784a7f5249f92b21b1ec0f7739823247772a46698fa60f5503639163c6ca8f1c982d8556877d143a6d0f20b4183a5c107d8bad7900c3db0a98077ca77038556b89f2402e848bad405d330024 0x86a4cc266c59576a35f000811a09693947569224623115d1ea493957ae181ee596ad4e4d47ad54ce6d0111590918c97a2897b04700e04fe58d289da27e9b8003107a3d0b5c6099cc256e58f150134ffe2a35cb1697eae3531050001d72c5a5fadfd444249f702ab711b44f8295db8b5ae5564194795ceae3516b65ac71c3370b) (l 0x534ebca08a7302f0faca19ba4540f78d9249fa300940ce8d02104ca2dcaa95bab98f9a5a6adc8b4850c6165ca28e8a5a5030545011f4c6a2a10fb60305491d270cc249c8adf9a950556995bcb46e1a60e15ba57e963ad64215965cd646a695475d91a42a072f2036b582a5a07024ea7823e98d582a7b69401c0a0182b86e5a82 0x5b9099018f98f1c8e3a7238e12cf4cee31304032c92302d1aca3c325acba74a87028065c25ea9ecbcf1955a024b48ad411ed13334dc070b1d4096129f1a6207028060496cb0d0115bda24d68191881c0a0ae5a8105ed5d26537874b48a32bda2ea32fce7a26e000ba7ca330dac10588f75a4d4a71c180ad8225827228471e0c1 0xc6966959a5150cf642217a3ea800c2d6869c824d65681b4bbb5db5ca21c80acf2d90ce3ffa9e3a30ea23aa03d1cb029680d463d1e931a8a0940d0cb69d4234134033f33e33d3104f0cec9873a33922974e0a75cdce4736335334333332261cc4cc0cbcb672e32d2d9cb0cacb672a2ddf4a4993d283273085263253243233222c 0x38a4b5f2542234aa0962943c658a641fae1c93c3d364338c01d4f34f3d0cddf8b14576a8eda3a6988c4b49f767554040046ed04d8d2bceb9c51522c9b8a1a720919edbd5944390bd19bad8508f425d0137a3960467f92804a6fa2a6924ea9ae5a27ab1605535f5444caa31e8cba63ea77a2a23f2522582c86114f8a14436ea7f 0xa959a06269a180480c08fac150592a037d13749cac094553443517d20a2035fcbfc00990000486d50d130f742a40441a43ad1100c11b533d38f580bb9ac59a1f99828859bc452af67898a929de0088cf1fe35120470c0080a45645901aa066d5287825010011bb504a1c8cdd8b209753c0135aadc3119c8aa2a2a5c26896e757 0xa2e182299cda062c350275d27730692f9129001a2042dd902ac1c88cc5e54d19d5fa1d7a0aefe9fcbda807d49255207a8e1b082810b438db4cb0082ace53b12a1fa003452180ac8481f6889cf206091a9ae9cbac25379343cf314c0242ed2f10290234ded741e3295baf440838854a2c8b6e2a908c6dd2fc175570c1c84ccce2 0xeb5a0a394023703007044d1f02820f485d1414ee0276e3a4ad3d448db7a89baa9838980815aea20038c43af242cb5b7f2f6a023524954ae4b528c4400a0568828300f352dd0e748ac7408a4e085d181090065431034faebeae420c089142f249256a5189b818087a97442688028240046dc74e5b7ab476e538f8ea576a6db999 0x3dc4ad7611100c40e773169343c104eed0a907165a823a73ebc48266720243cf29ad9f51b394e87969aad2d487d22353bd4d0cc4af4004301807dd0ff531d64c232693b1e6a969b4c521f5a4b7266a474653539486d21f63040214f44846de13091123613089a22a4a98034000aa0ca7f079a7d7985a423418316753a1e8cfe0) (l 0xb6d71bfc30201cc4d5340d1bd48b5fca9281c3ab4681e2a425c035e0190212bda1e924950ee1b9cde5907a60cf91ae9087c0a134a4a7fa38b51ac7a6a4a0a08ade0b1e20212e431fe1286bc31608681da7b69c8256382037a7da7d74e2180482223628c6913b3858602448480861e810d2036133313ed3eb11b4300906c51070 0xda548bd2374dc1b3879653a9ba9800023feca621ea24f4574d53708bd9e2887baf402418b1b868311baea750667f4015abf4d10087c0a08ad1075c0f3439a5e50787c0a29ea843897a4e34980582258a71ca103d38c4573020093102fe142d8830d7a1e7b20b3c5bc223fa78755b6ab6a46144012f706b8058225831bc36d14c 0xd11697f82553c4882b54f58b4d472a1a3829ff8b9e2668008181de9e5b755932b8be2420231b51015fd41f4e34bf543d4cf541d4c7441d09104fa6a5d6823a032254d95e6168aa1151104341d6f494b9dc2278ba22d24e0f4bfa9b7ea93f448248a811e66838932928537437de8296fb5a325ed862168300a0186bd401678b41 0xd0a2bba9a980346a10e5a911ce2b23cad53f2dd064ae30a6951d2ef4833cf413d45dae6772de6bf454f4c6ffea7579a88809fa9936285509b77785a53853c1dde907d85a5513e2701d6acde344046315f83af5416b87a4593036ec371056848d11747408a4e1433ebb5ac694d9f8428c4ff82553c488d40048358100a6f293c5 0x3444f40e5ca43447b44f40e43e05095ef714c3d13b4c011aae021e44f4ea2aafa1e58c03c45c414b3acc2657a5ecc60e1d9548b263edaa34e0026c47fb2a6ac6985a419f5bac043c9d42345c414b4a1628a7b5f143e050601d16c107104ccab6981a606c15701337d8aae97fa117039590117327d643e90501a7594bdd850e89 0x6c2a7a0a0eead3082be282ca66ba4554418ebcd84142fd2596996072415df16fc18b02021d07b41a406f95ab27e9206048e2f91c8cc8b7aa46abba9fe9b3e32ea2487cad9a8a69c69e6a99a9dead7e464496e4a0c27fe845a35209a67aa86a81a103e0531f451e72207f4fbe27ab20b4675b821d809129a22aea980340a1dca5 0xc478abcb5c51a032c1c9d7e4c1fa0b60b3240c4266d82a7a04101f93071e2af2d71412788ee219ade747a9087c0a1c0f98c57d87a317fa0b608c0f7a039ae28d00e5d05b059920720835c5049317c32d4cee31434bb42415f51078f23f0676802baec35783b1da317e9081441afc43c740808741ed01bce4222e1fa2ab7451f1 0x8008a9a983b9041b880425fa1e70a9b641f7d76041a4238022b6ef8002e41061a6df8e440bb13d168ccb45bb712ec08c43c718b02021d07b50dd01bc024d9f78a8a5b29f284a74ed4531a24b3847660571a759e5a2712d0058b154e50c6f011a2b01918052d30198c085b8aaeea5fa48ec554836e3de2c08069e82d82303de80) (l 0x51013fd547541dfcdfc855d5b744466ca2e6b8de2ee8d08008387e6808aa7aa1e84cf8d4cad3d940b60a604a7e0ed0cec3560c2402720197e5f59001a6b08f4837c09246a45dd4594fb552d50b54ed4f77c4a64e9f7a122b66884bf90380127a280ec10a415482ff429c4f265250cc091a7d6d115854c01a1977640a7a1e7135 0x444033428d097406fe2234aa890f5d0c5a3554357cb581c1418f3aa968450ffac0590b0921a93a1b65044f8446570d4634e33af489d21b5caa0030753f059d0eb2290ef9c87c3c320c24d8ea54583ce26b15182a9f9f641d6e24524042f83d1492462d6dd7f2101f082322ab7550890a798412f482654a126a49163d3020972c 0x7e009362b5d41fd04f542e18804e97038654f4176abef0d77ea42ea85b42551f4cc4e742bd0a3563d74280de262b9ead7e3f6808c86466a35a0328de9c67f3ff5455942a3c420903ce8f5a662162a6224b5219da858e0f0e2292211fb480d53f4d9f71ac2666115a44684ba8167a7715cf9cb15801a2f7a803a126b5adc535ed 0x95a00381500937ad60405ea559f61480cdd4aaada736b114764e05124ca4e0e0d04740fd39db197bc3a2dc561d5eb521d3bf4ecdd103464237f8904d5a378b6600a0884d532cb8660dfcdf2026851b425a6a8e2bb0c83414b718377070c02767d77ea42ef4d557d4df539d4eb547d0010135e2c27d40b225888633a20748a43 0x50354ad507542d53f433d3b2affa73e9e9a233d802420da30e89fa69aec9bc884cc6167795530dd8440193db504d0cf5c35993309dd43b4e7d3d3475f3cf4f1d0875fea9368109b94fcd7f2ec165a89a498419d21b488d4eb574b6090cd12ac2a1334a699290bd009cf28208944e7d48f640082249251c2d9cda726aa9bfa7f1 0xc018000a13a7c6ea61aead4999b993faed54a349c1d7f42a98a7968049fdb0055a3423d3a740c4f6da8a14360290fd672d314f15e818744826f453d49f46f6121e8da2901a287ab891ba16046a9a85bde5eda86ec0027b6ad5a066fbd554ab04fd009ef290d0a106ecd140227456fac296b12d9a096ab7a776831a09b57f4f6d 0x6d62d50f54dd51369aaa96b05a75688ce240048c9a242be272331f855530dd8443b74a04f2815de319daa51206275e888161e9ae2f82c9ffa2beea6d56b6266141a126c09529d3ab475f3db40e4f7d20c00414462514511d8a1e628ded2e253a2aeb79275dc5f3d1bd4786abdb51a0fe7c6ad9a076fc54326ad20caa9eed85a0 0xbb560bf359706fe15b5d64fad7a91810bd5c343573c2c2906141e50856808a01b606a62c6adc999b9943aef54ab425df0d12d27075fa728008049d7a0827c682cc54a2c8c8890b5520f7a2be05ef2851791b8213a04e80cadba07efc948696640640864eb563e8434284d14052b7e9e543573baa45c296b102baaf69e3a0de82) (l 0x1d769cb4d5b8c109e6808341c0278ce4a3a731d75809f2f0517d2f353b663dce119ddda5313bc09248078d04d6af70c044a7d441d76d46343bd61752dd38c4059b49440843570198d91f94891c1029a7a910ce0305a6c07fe0c1be06795bde6d2858a932b3aa5ebb0f789052d515d4df4a8d3a06473ca39eb68145ce542b7c85 0x8f6b3d0c76d0134afd6029ca3d76e1475d26287908a047a4390b8290927d2a59bd5566a17fb901d022a6a9986010ad43743ad1a20792df722ace1b3e90f3353308969e9240dc80e81149c505724aaf7ccd5a8ad0aeaf16ba404c0326d38aa36c23fcae4005bae402ef475d28b2ff5432bf55edfd24db8027d0bb816828279f85 0x99246c0242e28555851dfaf2bd8a1679822f54953ed2d0eb60e15fbfb52cf61353b71c0a78f40823926a9849010dd44743dda3a962dc6638e80413092022ba8cedc144e6a43d18a45303dc0cd92c063268b9e186d812187a59ee856a6a002dd60128de87dac46a61a71908a0ff1e29423b2082023e64805f6fad418a6a222031 0xf9af91546b48bd98b57905a0c00e3b2c9e007a5ceb1da236ae3ab86863e41bc582480ce83f80c98881ca39a91e86aebde90cb21a9c69c609a20e0a32624a29c2102d34a99092a5d525dca9a3e1935115a0fdaec73215a271cc96604d21e8e653911bd12bee168d8b048668b36599ad492e1745640b8b28b8e52d003180389b28 0x32c0b8d6014a64b61114300c23ba8fea45bd856c4301417fa1eb611682b5c5b9700a5f697fa9a760603b5d6e50216a3b0822648be308ccbabb4c827989605423e2822206186d02914b03df064de889d54d94c5b11ddec38d69d28a0f6b0647c0a03018fb0ab742910dbdab5afa88dab5b9c99955cf573d2e208c0c5d9e33b970 0x60a5d0ef498811e9733abc0bdc528b60aa83f815c86536a6faec7321ce5641e89f6a7efcf1400546970d009a8a808fcd7c316a8caa8da5a0c00e2785be807a5cec26d92ab6875cb61110055b80c23fa91688d296d6c0ed295050ff56e67122fb0e11103001eb0da052297ba5553672a18782fc466596bebc9d81462c45d6e15 0x32c9ea77a71ac7a0120229f2fd21248942755956d2c4a7e40e23fa926fe8d953e168a632c5a07bfe93e46d4b4070b9d017590d0c7e70883ef178482c2a23e83c80da92eca0880b9e84084886ae4535b50010094f108b446d4e74e347f58cd8a370c2dcba975afc35154e90b24afe0aa129e173ad92246f188345ded814ce8386 0xba02224e8a5acfabbeacda07b80caf7b4855ab6ccab5e817a4a226e895a956cb4b2fa9fe9c6062a32ace810b6013f6380b34b92e5d5558403127d48f7ecae238a2bb94a981c6f04d1b5d596a4a7aa352c817167975aa018c0122c9aaceab1aeb3052c265f652e21a1ecc5a860a0ad556bca0e3b2c9e00da5e68105f6b23b2921) (l 0x3545552d8468286c98f2d4c713d1af52af121c44c88954009971a028e0d896cea7a3f56a14554827c2a90e42dfefc06b18b473520d13362c1a284b6c17935089be95c1803c58b5171d3a09aacad70600b4c58797ac3e83037471891655441a09e2f32e25fbd9d414680a692998d8955350d89470483717de2d88d2333aa033b1 0xcea0a2692f854556c14cc70d160a7974a92589209c2fe3b8fcb13b129108a000b0839eacfb3d54a3524d717c4cd800165f444ad1068a5cb181f83f5c73569522ccd7b3a8289a48009073d549345cf1334f0883f3016622aa028a13654b8851dab5ab0b41802459f67aa457d2587ec1c0a7526d4a74688b2d8a12d703c4600d01 0xada5437e30b4c4d1390e7445d14744eda12bb0d4d437759178aa83414b7189e055accea83bf95019dfaa1c3009c0bb5f751aa0032e6757a57caa55eabfa192062c4ec3964302b5034e3492c31004af3ab4681c820a9493089ba9e59d4add5210c10015b08883ae453da8c0017bde83a61f295af1ec7e0fd1b5d61524d46fc02a 0xad4b37900eb23286ba454a0c47f86712ed4e2a861a1a244aa32d61685365d3c81c4ab52dd009aca880e3790751c4145cf14130d999822adba0b2bfeadfabb686ae63e80c808830b3baa2e9c6a925021d26e53c4d91695254269a8b8fe7ea202fe22d29e0346e4052deab0e531758cd14174d0af44fd50b4e31a7888616233aa3 0x1adb9514d3074b2512d0e761497fd76a860acba002a9af5c461a200eee05a0a09e023a4768b598cd9d6cca1d3de070e58b13a5668d1188f113c12890aba596fa57a0a54696da8c69051b91e49183030e94b566a5305fe3458004828c4470e6605e4026a3882b8de0d6c6245a92ea49b322296d011ccb91761e8cd54fcfb26312 0x5b68c2699ea0cc2a372568a7d050867de0298812291115e0bf119a95dc2e4a02ea7866e863eb86b107fac36a458460228aead1a9d5423c0649390d4dd4bb40679c10d5c1363755c4aa444518d0214f078d1e77c8971aac78db52cacf78e37fc543bd11f51cd70c0243a4c2d2d10a94f39b2c64d4c74cee313c86ab5224f0c8d7 0xb4faa76c38d8d55e42c92b00b523d5991df47bd4f032e32f4407530013f7432e70db45b84030901ac05d0575a2ae4a0c0a8a59a95ea75412f5c358986d4b284681a2fa022b5ba2bab46a6ba847804858a98309a6c10132496d3944c824467d8e36c0eb5c37b1a894850ea6b5b80ba2d52b52d060092d8a9e193a0ae997a66eb5 0x351dd46f44bd441d1ed54340e44a4b05626764048c5d4675b26a2bb1bd0e07335886160f6c8cea6cc026f808e3db17aebde289235ae3799bb175011fa287da1fea2fb7455ab58fd12b452554ab077d149a6290d3450a15b96e6a2a3075d624e2c297781d6b07a1eea2da206826d87db62ad1ab96ad3b7255ab577d05f594d4f2) (l 0xdfb3d20129c6c015e06d248024a78400412479d18117965b515d2025db7b0a6a21dea35af355124ca4e0e010343edc4b33f50fd44757fd7a048a620b07b621a6c910b4d0f3d188430aa8af755b8a9e051025ef85b32fd146f6137951d1f77c8fa2a78144097b7922fb87b5adedea676c614e884c00530d151483594d00901164 0x49d3ef27c99ab01b1d55abeeca38b2a1e63550e65af269a9af006da572501941fe444d74b41438307da4da0d6a7bb03535b40859bd4db6806f2b5d6fa53a0045b9e66a3f0749ccfea540001adc000a824662b04184db539d4ef606a0029f46830454f367e592d4ab482d5029aba03201ee00c6d4d4f8808c05417d4d34b4e3aa 0x1cf0b153bdaad8667175d9849cea7db065e0d3660736a6830ff00e251c7382eab74515902965f595d18b567d1d1ce883aa7fb422062043004aa74f8a0b30fa5a006122a8c0ded04880c6ebed4e801935f40a4716540bc61ef8b5ecda54f84a9aabcc54982c99ab01b1d5717c734d373687be54f95260b33873a7f4802df27082 0x3b7cd649bb135d8d6a894e7ad1db664b302c2328f0c7350352ed21b40672326ca3df369005ac1ef90c2e968018c0287060eec1d640a6ce81ca73a2983ba122d127da9eec194006669329286d1430113895adc2ccf1ef27c4d22d0601401dd3fa4e0e062b2eba541cc0007745002959f507f9420293cd4fb73e60cb22500964f5 0xed1410f87b43475716bea025f84a61a3ca9b2d9740a0bc02949e6a0ff5150149f6a83b095aa27a2b44e3992db4bc82d0031838307f430f3021b7bc319355366b5afd4c3488d5329b7a9dedf9465d1d1e14aa16d14b2dab85049039011ba053dd80a0bc35076885aed4bf487d52a9b5a0835a064d6352ea28137d771ab4a614f4 0x7b33b0b537b424180b408b418690648b4c9dd6e43accbc835495510993d06ee9a4ca55bea87d655b25a752d85771a2c326800a9898400669041a326bb9c0437876559c2d454c6c2efed1751405a0c0284894dbd22be540837000578a3522d02e878052930d22354ca6deae3a83fca10149e6a7da9fea83a0123e6158a9adab7 0xb1528005b4ae8be4317bd9968018c1c1847b0d59329bfa0d29fe82cb55799b244541ef40d0a1248317279a61552494b6995794004e4551b2acd2616abfadf159a6a48c2b4ca3085248abca6370009a4de63551150a123bea355a325a01211b5e76f8a2d4cd35340926878e6a2eb65a99e917aa954fb40363b58ad2e265b54ca2 0x8aad9486d587626a736850add725d582aadc9341d48088fe38391e34bdc135ea7924b560a72e84c824de024823ede9b854d3472d51c3533d88a9c9a1231259c2a27a3f57852119fd602ddd5a498edbfa9107e511a20a8536086287235b22271dab477783e62ea84a4f74636aa20f99e8ad048eb2af14c574d774c7916d9021d0))
(n (l 0xe41ff2814d8ab2f54f7495d59ab59a398e9a9bec554e8d0b153f6a44027c4b71534bbeaad5ef27d0855e11a79360e3847d76a80da4731c53c1369b42abcef3175add7e9058b25e2a0012fa07b792847d76ae19580d0b153bd000712a013835c12b6904cc51674a83f9fcaeba398e5a9aea9bab5bc294e86ab4d0d02b4ef493d5 0x64b0e3b569225aed33ac6aa4883432eb47c6070d2e04604eb6919fb1956f753ed25b568b3251d7538d8b29d3a1731759eaa31be35a52bbdc425d17fea8ab5e982cc28006c2bbd43a377d5566d5a70fe1aa85437f7154b8ef52821bb93a64e7ad2b6c50121624e58ba9e00421935deb2e0d4b6919db3158b2cf1517d78b34746d 0x23d5a5b234b84be7a086b63a6ac5ad4d48d3d14004cdd4a126b570b1b5a0aa39a398f3a9e6c694edd0d95536ae4cc96aad8e804d05ad91a5c25f320435b1e31555607f56c87c63ca00fb12a44f0b5337a6afc35400484d19f44ed3eb636a056b36a81a4c6ad94731df53ad8c29d7a192a96d5499935fa28425f7192d962d41ed 0x1d0f9cd357c5007522d377662a624dbeb052adc3e70993d0d34c156d555b87cea5a1321d1b9561e1c6fd5bafd2e3af42e25492d566d5a2d759cb38551b49ed5e2a41a3eea81b1e53c743e65ea624dae858119b7a422d94604733bdc837df9794ea2a60b30ae5183c6147424dad166a93babb56d347cd4ff63aa786878ae172ae 0x7f43d8c5f014ac6ab5aaee85c86c87888caafade6c9955ed6d35b2d0d5ec25a8b2453df44a404716af4161b1852115765ba77d9a4aa56945ac053d74464735736be55768baadd108241853d0002614420f9c24004c5d55765bae3a0ab3f3f12ad068afa80eb45549d28757ea91e901aa1ec854f4d111992989371a160466f6f 0x58b041308e2fa98a9b005199c3a39c8a14153234b60e1a162a0492079bcaf05cd98514281afda493b318024e0c8af72f54cd293584aae6fe6f168e38e73e52074067647654829e5cb6100283aecda8f8c44a74b8ae406e6d4029d0532e308372f54cd293584a2e7db935589b2cff936ebc716c48bd52e808c885689e014a5735 0x8ff6a945d5094a8bf8585817b27d0f8a74e381046272852789f9205290910c238bf2a058a81248f961e6ba0c9a72adaa768b9309b241ef40d2485a0c012115eae6a38e406f2eca657d4480995b0841202d64ea223cfc9cf96ec7a810c5deb87e1c21e68c014269b05817b110972ea72cc1a2afc9975dd6fca4245c70f8a74e38 0xa343c0ad4cd293584a664d5ec6547cf0490590df980a0bb717d7eaddec95696a936ae5a8e3834838840bc5907b21d01546d2107e84877f8d4e35194367914c2c75c4fcd253000345841f962ca8b60dbb9a4001082405ac9d4447cd53759a9c6a34b155861b75e40b5b97e021892d5662ef5c3f0f346056180860f98d3eb110ab) (l 0xe278e1b234ac7426e5ea4dac8ecd54c49bbd0b0233874fcf01190bb1297282e7caa66949ac254e15cb47cf02931368a9e06e67aeeb7e521216231f8ce8ba924e65a46873d7f2d8901881c9b3a9d2dc4286803aa14396ad90f8c6ab1e54b5113d3966af0208b1b9851f196c8f2b98e411e6188878d2e014d5600765a838e9cba9 0x60d6db483db190d5d2464caa7694dac453e758ad6675a6d5adc025b5d1394b79a4880824466e167453dc12cfd54dd297586a7c6a0da6969098c5120588ba8a0810873d7f2d157fd650a8f10983534b4a0c62985004f0500c989377a8db8900033c5aca909835280027fea8a982f8e87ce079539c2d6bd0480abe3ac62810963a 0x5b142f349d528633f857355edb1903fdd444cd1eb8fe800d0016534e2d512003788992d1a20a17374dcd471c228e021740ac0f60ee9ada6c69cdaa46ae9adeee0081490f165ccd5413257282204168bfccd4344572232ce4d537587fb5439ba8e3f513158a4c3a2707f4cc1c09e4c67cd55ad57355dd93a87da1ee8a0df6ca15 0x8f50bdb399529fbada515970b400ee69b000018108d1e5b075d8f3403ea743551d2a758ea7e690db66202242efc545443a68f256730a0023e57e5c72deb46994c96a4832135b3d573474d73f440f72756c1034f302a00f80062fc55dd587652a263c98472a558b6ca5b8d5434a8d6329f7a292012a1a50a7d4a835f0a936faf0 0xafeac1ab16cb1442d141e00011f25b32c8d22a15300334a0122a5f9528303ac16b01b2c597a885a283c0784047605734a26f335b693212c51eb461d59350cd972b6d48cf93a007d8dd1cd65d28b68db3d70fcc5d6ef5d2d54f4abd64a9fda2c2043a150112236d0487d02384aa44c02e654d299ad5cd6d207da9bac84ad460d5 0xfde140264458743ad07daa5b775dc260bd956b749bd217465d5a350dd43b510da4acc965eaeb6aafa57eb35502d1814d958b4735a76d8408e6098f0982ec62ea5181019747a05c52ea52b2d906b52152a085ea15ab61a3c7d51e3c0b06ac9b2c5e6ba5644ddcba1cdf1875631e6d47c96ccb2348a854c00cd28048a97e54a0 0xf8646ead7b6e20a2e1519164f5c9d041450888381f3720042541d7d5634b0d672a07a312b1e8e6b56db4866c6940020226b3066c164b14b57846f5a80cb64b624227839c08016b8c7bea42a156b52a062f9a5000ca6c1aa15d7fd50324227839c08016b8f52b1aa3df0e5d214044d6608dd663f6ac50592d2eb57b5da87eb3fa 0x1c5d1d9893a11b1f7748aec6ab3a58eb3d564d5a5c54fcae60c3eb0db3551491234386bf6f4bcdb012d7173554174c0e1235c5d701cc143aad4762815d700108d596c12e41ad4e02a87e91acc5005907174505893a11b1f7616ba45763559d2c759eab268e6b4b803e2921c746032b26b8ae21d2d504d23b5a35abe66a463814) (l 0xe16ac1ab57cd544cd12f61014130b0abc1f95a9923ab0eca0b1ea0feb2e808ea941666cab76b2da1abdc4d39668aae6969ad2541f46a41a65c20b42ad7826ca836e690002a095b345aa264264a01233ead5a24e8a0c18a9987e5565d59b664a292246870d7ede947bd3eae6f8a0575c00423c12ab2dad4e02003fa46b3140164 0xf295159e9f2cc159f01a34f84eb6069f79c603275359f700980a92b9aa899a25e9a7ce326041571def20032cca0e3c2c7d608c8af02582aec80146785934838ba15ed133480d76f569758365058f5c5f8f167d18b9c2dfe2ac3ab57c691512a68d478e35387d6567b3030b8cacd46f4a0e98d1e9e2ac12a2d83eeb98999f5478 0xe8e6b7eb8baee6abba5aeb4d508d0021b16ad7135caa016ad9b3651334506d76e446c40041c504acea844f8525a00b6bae1cadf4505a7500168aeed650154e9c39747a353cc93d90e625d2b50555b5cbd13345060c3a65b0b2a7ca6aa00097a1c07d5f140c9b2d67df9d6025b4ea79f39c274e61a8c6a71a7c3eb4f16a287dd9 0xa7b6ab1a323188c54001282201d7310ce08388155dd41808c70e671446945ab6a3471c0046c00200f56bd5b766ea27689ba284e1570db9971b5c5d067d17d6db4026a0b36577755ed2db5a8a84e83cb9946e40063fa207560b12a81c78c1e2a110c72a5fc2d63a4d0ed50c22a64344e06846387546ce28498ba41a38fe180048 0xa92ad7ad46b20187f66035907065a0063007012391ae36b87ad3522bda5dd7ab68800a52400a50d8b76adbb3954904fd757672a362b8eff55e00905022bda3723507f9d292ba8e3e05b8bfe1929a39ae5b752e3ebbfab06971ad6542f4225d0a392013f05cef6415bad692b4abc3c1a7026dc4460f43912bb219cba73ebad6a4 0xda018715255af48af88c0e56042336364cd4a999ce8406d82850a93752d8426d881cf1ddce43a9583a932135b00032383294a538480a92ad9ae378d8921abab6eae1b39514344fd7575e26cc28d6c1730d5d065b6249014b8ef48ce56aabcf72114f50a8ad373ccac7599567924284454aa34911edf406b16a6ac68006a895bd 0x3b55cf6a6a122022b66dd8ad5a31738fa00eacda003395433474408854b40add4084a0436109ab76adbb624e5471e13f5e368b274d9e46f9a5877a46a49e3e9ca808cb8ee815901416df5b6d00c600e2a4a4578a6426d88dd41cf1282a4006adbb39513f5e369cab9fcb8eac3af174593617a44a5e702d9072c94c0ae40d46b6 0x5f1b2b15218e102cb909841da766a627a6002a4883eec2d9a83f900e37b99ab56cf5453d363c54d773404748a36009ab6ead3a0333e572f43570290a95db6f25d8b5659e2979ada543f47a62c88eb78804607359074b4f9d7828bd111a1e33554b2c62a8649408c726b32a035aa3572c7b90238e455065d98a4a49c18c01c049) (l 0x6899b88319325c6aedb3e51d95195df6f45cdd5974bdd6daa21a3e2df563f5d5d5535524004088f3d6ea8e28b2e450bd0b099ec39680099d29880480da39b615e2f48a29937b219d7b392f15ac2abdae9eca96216d16ac4a2488a4a96216d16ac1d72d80146472a4a7c80020fa682952a191c194a028152e435bc73545a214a 0xc2ab39250124ea56379f6d3a4cec0d821a98c381800014fd4e35aa73bef26abdd27439daf4e8adabaeb8de4e4e6eb8155ed5d342c56f578d5c36f64b9d9fa8abbfb46823725ceae1b3f51d13a15bd71bde06fb460142f65ccd1b91d19fab7dabbea3fb7b2467915e3f2c86badaad6800804f8193551185af5aa001f5366cdbb0 0x9c973d2f3684a2c6bbda50139629426573d2f3684bb2386c165b45ab00cad8973d07dac9af66c878950c3de00096ff438142b6a8a6ae9a457aa3a022aee80caf7b7e2f1521164f4085d9dcb35eaa231f53c0ace904b89552d019aa2079a02850ae1abc6ac9b3f544b55fd75f6436474044025bfd1419000177a900895bb80077 0xb3743238025eeaf7b4355977640ab82c00d86c686b5617baba6b68f0248da5e40d8f40c3d2714da2e9a0fb71be86a576af7ae0558b48cf23f45009003471f54ae0e8c14457b76435d748af5f36fe5e4b5c54574865c8aca6abfa052ed6800800e614346b00d6ee8d62f14aa868a807ef3fd600009515b54535ecd58755fd717c 0x6edd53d65d746652422a5aa0e2e85a80dbad4d58d02ca7ad545524b36d1157cd5a359000f589ced233c240e11c71817dd7bb561d76f643657576dc01d5aaa7a002f35031009aeaa2da442240c4a75580322ae68581193965553a88484afa0ed9a9d109e9d6e54e240068a7f949086d5775d2d5eb4d0f5d34bdd5db686a2cebbf 0x52c4987ab3eb8d518d23124b41040055cd022c609c8943935928756daabc0ed57a265675506d6968adc9d4daf2a2fabe6af3a09b6fabdfa002c4b4538df414922bfae6578745cd471d76d2ff68aa2de800eb1554d00901177357edc097a2914b2dab1681caebb8c17517dabe6d11566dd9003625038966da008aa88bd0f5585f 0x11001bca821a1a71e2c09b076c4de90bbcaa09029a844df50a5dcacb81239d5daab8da1e32c5808c39b01b832e354f9b28e8d0f787209f45e9f6a002f65b02adda636acda49e824bbbb6253135c8a52ead1a01346546748e41fd0f951238087de2b55b558d6a75c5d1795975dcd76b5dbd02b64f56dd3174a4da2ab67a266f2 0x447c65b23ca2e194e477d9fae954d5609b77e98467ca1c75890bc8a1a47eac9ab8e993a4b6bc1a39951b49560f464762969d061763694b70552f4c7d5af5cea8e6928810804b9140045a85458245e47eda428c4ec52d1a0b2ebed256deaa5698dab56b9951bd24901900171a8bcc332f04eb698bab4eb9551ad241a42db9549d) (l 0x3c420903a3099059a456be5bed573d32f682c98d2ab696a343b14b5e838bb5b4c5b92a9ba0322c200204264eadba062e9547b49845a85858656c8d561f1b7e8f2a72cb8655585c67ebbe51790b172d32b567d25f5e1d2a75caa0123c6b8be3f6800bb54c4d673694a333b14b56834bb3b4b5b8aa99a646ad9ae8547749640a40 0x297735f4d5d74cdd5b756adb4ad05d396e8aa7ec5fe06239959a65eadfaf26820ba56f0a4d6b3fa1034d5b3abad5faa906938b0fb8a22822c3954292243f1574d1511a9d8a5b35dbda6adcd40847ad00131b59ed711f8e8ccd53b682c99d2af698a2d2656addaea547f49a6baa624f1e81c85811804814ad3a0f3455ff5942a 0x35e4ae8d80efe0c01ff3093717efeb555d4a9f1ccd00d18a1aa5ba986abbaba6bd9a356aece6746508c025e2aac9801bf44adda2aaa5c0374beba2ee4a232e0c00417d08909133db6aa2f4aeed28c097feb28c12909ac51bb93a6caac42941b551e91205242ad1b70010bd8f7a0130a4ea68acd0942c17108c04642c6c65cd8a 0x7e57240640c77b4d6d1bb40a414d7195d15a02135d832f94010146534569a8549e1aefd57a4d4d1b357ca92b5baf6e9f00323569c9be01cfaf14c0559097bb404901da5f43d75743b6acd14bbf1800c469071c77f4723e01cdb200954ad0664817d0f58efb5743b6acd14bbf180ecb3472273694ba9572009549d54d17d0b5b5 0x4113a2ef78aa706e1d45c813d4a9f1d4d06009e56da0ab33a72846092457d715afd6195e96016b1039031e2d36b472d0197bf790ace000f811fbea38d5f5d0397f0a4eff11e60db80c68416787760c45835566d747d0059b49c38e8ad7336e041259131f7da81b7400570943e0090112218c9e4eaa2b854583e17c461afd6375 0xbc6573f45cab0ac20620a8031cf58841040c78f41459c420d024740049488800969b5aed33f6b6afe6a97a49eab8ca1b557dd66d2b8c01b56fbd01c7492f221642ef45c818550d87807638f7090d0112416466b54bde4af15488001caa04b861f2740aee61748cd66d6d7d0d9a56b88856f830060ebdf00e0d70fc70d1bf4040 0x8c1e42255ce283ac8b9b4b5652b5653f9d275e17f907b9a0ce2d5ac25955b9d81f73088ed59f42079eaa8e92fa5bb3e07e2ae34811c730fe5d11690348f11c4274daeeb14b4d2e34badf0227b563d21af51d0a0c3e83769bbafd6830e61509485afa90da082ad72b7c44031e01c5a0b2f14025593654f9b41d82745e6e590ff 0x70bc55a601434200059426f696a414186e6f368ebf07598447eb63a4568b8719205fe804b08dd6ad1ab5ec11a6982080951501135f80a67f3a56ff10ae95a019320f3d113c64898d0510cc9068b553de8af357e3000936f10597df478d6414f34097222f044c085d7daa281481881c818b167168f5acb2f56e66c52203d1b565) (l 0x5139a04f119375a00fb30b5ea251a62740123c00080862e9a6133b4225367cd953e013caeb2b6da1803e8c012fd056f7764a09a480c4150077d57eb47dd67109176b6aeb118088461426c374543ee6721fb482d09978a012ac8c3dda1b2a7c3b0780917f0b48e4832ca1628395688eeff0065fc7738e42ff67362bba504cbdd7 0x84d77e93646cf0080a00c9c8f5d520713ec4621617c70f4e9d025dc2df5124061f47ab4407c36bca416bddaefed71607d0c9181b76a3a299df453b03dccc0609b2cd45ba5bc21819fc2f26ceaaa40ef4042173fa1b1d0450ffb4c37343f6207488d6cf49ed6f347fdfd0749b21edb43a0f72bbdb43650049d83c139a00241ed5 0xb5e5b92878af12250049858d9a2b4ee0e81145e35ba0f69f1a223400223fb369bb6b6a76579aa18074931a6c129344895a4089b5ccd5bcad8a74cd5048c48d40a0b01b3bd5e979a8be4a1f73f8cfb9b082d0d102b9fc9b22d2001da2a8d3cbaea9003dcd94aef1d9b40adc74ea1ee01251e943ac7e98fa022cc2e1ab9ea350e 0xbc4837179d48014cc242bf036d0c8b835f80422b1d0bc3eb5afd0834faf44e9b9a883ee7f19f6574487be0042ec2fee82de8d43a135dfa1dc9b3d5040a008092e22310b0be393ae4687c807f02ef3d44004fbaa446be0698089f3a03f688574e46db579067092f71f4dcdb628d03db1b748ac7408a2f180ee2c09aeb3ce51032 0x717a75f8db32f4d623751089109101fadb4284704e919a232c242035d59afc0571663a698566955a11eac7ba21a1a0e2cc6959a6cbe880e268681cb38497f4957cd72f619df028889795945df6ec9c6db2bde884978c34574895a21a6792e56807f036e496c0b745101fd0d8e39741661aa1ff699a207ec456923ab0eb79a094 0xd9e849bdc008d896eeb955019f0ab99bc1504f4407959740a40840000ba119b7d3f0e8b85004296f2b018a118a68c911a8c43969a77251617c737400021e9daeaa221d3a056b2eb81a053e150f1b50441cb48bd03146a1d09c6802b92a71e8c42c2f8e6e8003a786017f81549d48600fb5c8ebe44edcd5e040974804ad130490 0x22f7a508c51ae598bc28e9fb444e6943a48129606566ddd72aa203393a2071fda6bf06822157ac24f2f4d84ae9158e9a65d58e6c07856d480f564d2b74444203fe36388ed80222374cbaa90587ed5d5c829a3a012b5645e800497b5c8e9fa185ff354dd6456b688ebee66af5abeec35af82f101cb882b470e8e81145e1fdaab4 0xee25f5501f7b2af4aa705693e3e5af3ebeba717799d83c39fa4869d00231189caabaf36d6070000993a3ef3390c2d0cee6d1b5c50f0fbca9f799799d84802df76551b6e389286ba2539655d76a53a02c00100cec5b75e1d12102b9fc9b22d24f205155ada2a8cacdcaa800830f8541380741455695e6efa340744fa3f0bbe670) (l 0x1092d7036732474a5d6b93178948887b776a8042a1b6d41b492d9cc91d2974784804ad050587075140b0a00eb615d43dd1cdac333361dc850fd7911510d1cfbd24f40c490d001bd2aa067ef9947de67200159772ace01f9975d8774026230113a00849382a00d1824b5c640a452550f4a854c4bedb540436376879af22fa155 0x9648c5c9445db6a991419a30360159a984f37004d6d4082c131a01f9b0d2155b0ae8087268bcbcdc0240871ebc8fd49840021856d0b0ec6941b012fb0ce8b882826eb89a2d2f335697194e5d302113592c7e6883592cc0ab438b3b1d4d05bd0a99aece95880346095d74c92ddad4477431613a00b65e742c5cb573d7f188801d 0x68f5a12483f814b3942fa80e935a4bee056e37674d87480e036787cd050e06f75cbd0cbc585f262a516bf9d47375cf3b2bdcfe16162ee6cba86841dc2f01123d72f4e06f74dc012e2a6c149f2c3cfaece98ae4ce959a3c403b0be935b71ad4eeb20b7fa562303103971bc92ddfd0bfde0d45b41a46242c34dbe2a2169a4f07e7 0xf4b021d0c53f72cc542ce481dbd0b1e0c0292da4be8009d10bee056e6b2808dae37a791c0644043099b06edb96e2b855d1ab6d004bc899808810b469f229ba7ee567254c1056dd0032ace838038a3f32f5abeeb9db12eae6898a3a0a0b1315820043f78185c8d0bf8e803ac7904945014010e2d79fb680ea909a90692fc9a50e 0x26f4ba1de140646a550f8a8e2c30b02cc51b922021391cbaf430fbaaaebc56d91a136528d4f9565799d904ebf5ae98496d03420b7b3913bab57889b016840800de5743bba84ec3ee36742a6ea78666b0cb2587626d243a96287966bcc35b55ed2d7ab0c1a830aa7a216c01a32287bc47755aebbbae86ac3085bb7b805343896d 0x49879ba651c9c11789f03600eb2a40449c804050e8d20376809279f9e011f426507d283622d27770eba18dcc1089ca8c8006cf5604f68c4b50dc3855050585f1e0d1b100fc30f114800c733446d83f646b11ac3b5d77b58875a327370cba18f2ca8754de05607629d28343fe06078cb27a3964d00101182a00d1886f5de42240 0x10a89ca63317ce4df8ca0ae297346889ded2acee819d6f831b9ec0127792de7d3110cb0bc12edd40cf2a740346226db3a201ae238f40b678320ab068fcedd755cafb705484575978d82f624dd3ab13a3e3df534282b6f34307a478133584d1e17804bdbeae3d47641244ad1e0030b1d62df171ca3a2fe3513c5042d2c265a29b 0x3934ba8d0858bc4a0120226db7b57d6be2577180be3427a79376ed2acee1df323a19b1b5c6975c4edb41ba726ad9ab769402e698df5c47269a59408553198be00391558748c8e5dad2342f12804808bd0d603492e7c643e9c9a6257130ba57eb5d0e7be251e787ee012767946849d8374bc3b10ca0c16f41fce5dae2971e9669) (l 0x44b740489af6e9eae57dbd6be8501262f6c037b50cdcc2aa7745fd40086a270e8d613591dae26da20beadb4080b533d808c46aa90c91e7679120d2291ca0d063e0bb44c0efba4c30dbe44991c65a0534a31e395fe7a987f633f8343ff42dd4b3500800293e2bd2fd937d219051cfd6c221163747852200102124c03460aad209 0xf58d0256d3c93a4fc18584d165ab1b65a7e212cdc6d7125d6c22728693ed249f082cc41f2c356af06d81401108d0d99e0dcd2c1c9a1e998f00a0ffaf1e8605006c8b5b1aea1ee7aea20d43d5b19e815e65573eaf8585f16800b7d3494403f0418c34b3d331ddd75b55f643b76e9eae0c3dab0d4c36b27bea56dad0133d809053 0x9a7dbb02d5e62e8080d2f06b25ad1c449a1f674498284aebc9a072f21ffaf1e828f2068e7d0ffa36786066139835441dffdfa2ec014890e8410d3487ad834d9901abe645d633dbd8d8644ce909a4a33a618f9b93f0fb2f926e721023d7c29b759dbd359f600a40d4f5b14dc94ec25beca4ba6e36b8d844e109a596d0d27da18f 0x680d37e6531d8a1b30dcaecc21f24b0923370bc5c744cd02983911b4b2d5c77a0510347c58636f9c280846a812b24d9a79274826852fd05ab24bea2932d1265f20d0680d347ee3617f7c9d112381a6bc634018a4bb9e7a000063a1a68d006292ecb04e678596863f5144fb50d72911698de053843915d4ee24688178b8e97ec9 0xdf1b9c1a0109e5b89e996be43f71b131a60e02000e0d4bcb006f663e98bbb750091b3879653a06f51c0c75e31a00049b40449ac78e57f9ea60d28ac79e33f9abf213632d49f5307011d7d49749c961e4b06b8997827734881d294c7d31776ea032ffe98de5fb2669f6c3fb8d5d816af83981b70cce2105ece20f4bdecf3940d0 0x85896ba17f88111ee4574383114171bc34738b196930ac0d42298f26214964bca0cb0bc8adeb7cce718fb2f171df22ebd50626eaccf8db47035d78c68f992f7931d20f6105c6b382f171d0817c9d7af22841b41adfab8ea011b8527c65afe6a60e637e0d503a5298ba3c008cb6bc9ae9d708e067a3f71b0f18d019ed705c2386 0xd022b4c5cf50c0120484ed15b5e2d6534d0ffea8b8830dff329b1beabce49ff5167a3a0f6de6d1d11abfa90362cf497d050040c9d036028d9d22ec8518f34dc684b7b97b5927d23901f9036d23aca6426f4d97c6246a662e40740500442b60484ed0d99e2d00b343d102c7518a35dcda8b0be2d0fb6807e90050c4c854b46596 0xaad2c609fe536372a527c43b8f5031f0aa8198fbd6b3009560007dc3752df5e9dd3082c78227c6ea5b70014c545153317ee6984a14457ece304eb24cb5e25f2131f64dc099b9a61285115fb744cbe509fe0c00f75e270aeba851161ba441b8bce7aa8b145abb127ddcb3eb00148e8891da36254cc5f1a1dc2ba9b2ba8c7d22b1))
(n (l 0x4807eee4919788862d718ba05df28048a6f0542b4001ed8e833e9fd3c144c42b65078b4d0f480204d37b9bb27b5b7449f554bade46ae407442b60484ed78b61452058d4c62c751889bdcda8b0be3eda01f854965a11288631740a005a8f369b4c023090afc9970a3825a85eee70f243a698123af43cf5e1045a3b6bf83d73c93 0x4c7927480c686a0d18c0db5548dc7d91310ad15b65078b712a699a1f84391f9927818bac225865d87d14d0fd2fb26e720ad6cb532166b07035c436a19acb40a4df718bf3476093eca6aa4b03508a63c93a5340a6dbf342761c160a49b462fbeba18b0a584d169b89524bd40d2cb56af42b456d78b4204b1db6336ab4230fb6c2 0x8aee8567aad0688897ba6c68dcece5b464d4e814924b7f3533d5abe231396ab5a9d00c9c72aeb4eb98ec77989a468e0758b81ff80c636bf72fc54085e414d902d42f468e0758b81ff80c636bf72fc54086843758536fc2c4ac43e002397b8d0a558064ea663c6c1fb4860448078e522be1aaa298c10b32219f628d8075606a11 0xf378ca54280e8f004f006532412443287c484019fe2b16d4eef59a1b1569b9bbf53377fa8d8e0ffb16a953179a0034bad1eb01a4567774c3ff482c780a16af4a24dad32f77ab8a545344a2578950b22840dd6335a2d38346ace69fda3c36d04c8ac925bfda50244fa6ba5f69b3acd69c19643c2add2967e680089975ddd9bdda 0x5d4502183c15cb6d060fd48e6ec15a4464aeb054915f3197fbc35d35ad220d3b1fdd37755b60c220d4c2e9a864c8debefa6847debccc605674577b25a07a3f3397af96c93a1a7fbd663281336da24b80f7434eb4bed6c75fed9335afd1812a948b86263b0d0d69b4e81a755e6577830768481b0dd4abfbb25eb30d5eea14d9d7 0x831bfc20524da56dc98cd1d43c5b819b1a373b6dada6b67ad8e9c7a6451826fec05bcc5d729adb01eca3a5a221ed111708e463a5920f2112a440125021ee62eb55a8f6beba836800b75ea95acd6a76acb1a68608f6b6d03ca66a4401346541b49c0fd996d68f5ced7d74c5d6bb4e2d8b7736a37380886cc7da60eca1ada6805a 0x575aad7eb59b1be82c900c2629a4ce5b424129ebf5b20e8789d0362282b57830f0705401915e57785fecc36fadb6b8df183b0544204d6cb5b5d78f652d0711b92d92ea792840218a7678994c4c2c002de3418c1bf650ac2c6fa5473dbc5eb799000a73a8242cc349f8924aa41d6c64a616f135d293a5e64abf7348009a048fa9 0xd1a32728b44bb1060854206c66127b9a6caea33b474d320485dd041bab8c9241633974e3d35b790a093186e794144408af56169f2ac8ec42775cad6eb5fa2f26b6c6fa0b3a19cba6b6f2172aa0d3c756b775aad7e8bc981b1be82ce814e81b1227dc3f20193486bd672da1205abdadd31b75ca1ff213af470f0b0b4f95647665) (l 0x601d562dc5f50362fdea119d941f1d8cf4d0f35f478031353490d7af3541c6587a3464e516897620c10a840d8cc24f734d95d46768e9a64090bbb756083192482c672e9c7a6b6f21630d049cf282881c88115e9cba6b6f214626db248ba7cab23b109dd72b5bad7e86cb59b1be82c9d036329eed0ce444f8d7a902d5e0e32c3 0xba71e8eda6e34fa0a4395cd7f44517121d0c30e29b6a1192039d0e2f2601fd5e6b4da57f80ce5ab24bc02601d0b351c4207298c0b7814bc28d06d354fd021c041975f1d772baa324bc58ce5d38f4d6d367790a022b5785fe298e9df47f483b1c09e5394680edb257086a0ec36377d19da3a6982ee9a09e46ef56044128b28aa4 0xa5bbcc3f83c3233fe042d2b45a5162480cfb07b80919c2fb10ec2da99ebe5b18ec41ad26b17a0187ca69a9d6841a06e88036ec31a38200262e970f99004fd13dbc5470685eb08ba045fb2f0a0b3cfc09d8976939413a88618711121db4dc2039d30010190290f13135b7d227ca562f30339379aa395f44012225363b85e4309c 0xb41bd8e3628d00c4473ebb35717d2300101104344008f624d1c3608d04d1dd7d761bd0193234764be47a45fdfe2c94c9c86ba924002627106e08dd6ab557f8c226bb9b5bc28cf622d717dfcd3230422d88f433241a6d1a740fd1006fd86b4a0ed92804a85a6da0980898fa3a25e35803ba9e4ce675734a5d22563c2422066c8c 0x11b0cd76b21b08145a20ed720a48cdf50760dd91104e3dd8b75ced54753fd94c28d48e1e512f9a922d7eb7bcbcc1782fe810b59b10682090099ba6420d45377b965c63c81443b45831965da2127da1e7135968c86458425ed111708e184874ad06023a10ca75a3068ad1f5b903e207eff564c4ac4b665a540d6a00240c8c94d 0x47b1868260b243326e9a1a673162276d111708e198a213adc7cf1d9aa26cc0804dd8033f058a906a0f39ec633dd90b130282c2d107eb9052466fb9143ba585ba000f7d79883b6464138fb62ed73f523503653003429d88144be6a2f060d0296b7523d7ef621d04933b4824ca6d09c28128ebd47f4f9e001442b0dca9c88025e3 0x54d49756af01242645d08f5fdd65b42ff9998374b33974f1d3bf5bed7035c1d81b6a3fb251b680be8a7e2c1d32376761b655a211d712720cdffa29f8b0728db322925642d108eb9052466fd86ab4c669956afc0c04d22804c48a25a85bcd491ca65e005a31681ca4bafee812e480062a23beb5fa3c6c81a396c59b086c6615ec 0xd9015dbc005b3644e29e4ab405702fa2038df2e29c6f854e4868d971ff09c48ee2d27f0bc3b7f688005eeef0ad8649f1c92ad1787e56313356f56afddaef0394016831a4422038df2e31a6800a71b363b87252e3fe0d1b2b44f25a541bf85e479b15e9dbee54b1775fc042d1b7121ca001770e4baf650b4bc51358c94d335175) (l 0x6b832d18c08dac29bcd5981ac745e6dd69cfac6eb46012002b1b0282c0011e206f297afd6999d150098a37b06939347d784814ad6d0d875c58d814160000379f9de82c989ac8812069a5aef472e806003574dc206b6648b979a1801a506935c469779806596bf9768ab22f0d0493e7bb83ce0e2c5c800f71f45f92c3fa7e075f 0x969a4275d835ea820507a601fa03d75f8e66402c272674525d80b600d01366a7226f7409d872c7da641eb1107126fb4080334392a41ae9c0d700aec582169708e019c8e0e5085a0b3025a136aa4e0b30e50681369e5a95ae27869a719bc87ad6c067aa1d6d3dec08ef051bdd0200cd0e23bf6e04d4adbbd5161688634dc5da67 0x31c53079027e296ebe9a021f4f63d022a13c95b4abe9f0943c20b7982e47b27c4440182e495ec1da654f86808792d3b591b7081a8346959fe835ed7007e983436e2c3539f19f91694ab607d817654dec5aa098c818814160ec6a0a92807e9774145a0ea5f067bf950e205b7087a6a4a3398341a198d65b478a9cba05c035e981 0xbfd1041f6c271d6ebcbe7e6018e2fc99bd932bde18f9710e8e49a313568312868b9799d91d68668001ccba7469c5c4fa91913f36195058925fb9cccc77a68f848cb1b68538d6afc890b93f9001e44f9d00cf8170a8a4fde6ac911f11469cda00006cfeed92a9d3e6b88508b87621801913e21ea50204abbc35365e6ce728860f 0xb1174e3114639a2c9c894f750c068d1e87ac34683cfa0102112f741a07ac34694598889caba87b9101fe8603fb360c2cd97db265d7691d1ce7d060fad00fe0a1f401f07db1043d65f56603baf875692e90bda3f6bb08864468fcbb4925a1f6c4155d4271d6a0ee596ab13d1041a424a97426a34b84a9a03b1bfd10511fc003b1 0x46240b6e1478aa0ca3f10943133e909ef8b3c72b2a7f0a3a1828e25ff099460a39e333aad6c1faafe9f5ce5aaff926ed318ec712220651882ca35a3ac6eeccfbf9a55a7c2d001fc3fa18f8fec1869e4d80c074739b40317163d113c8a0d33f5d85660e37c56c4159e82c1f0b4453b8a00053484f045a7c4d3b1542e6ea12010b 0x814ccbbcf53a34d978ccb00620db9f1ea3963a099d8164d8c80ca31031050044f740e4ddd2e74583e1688a7508003dc7c0105b086878ada658019462f8b102c183b851e21a0d0a830d1b1c24279460a3ee678f8024cb9aaffb10ad6909b066985bd14aca51645957b4e4b57e0867131bf0255c261bf1bba426ae066211ec9819 0x18dc05f1a13d3da65e55299bb2e535c1cd571d1df0cd88349806546a54d619e4baba3d747ae20888d2e29336f33b10c00ce2e27de6a913e7074095b4f22cad0962176c0e15c604286111a72684d1cdbce51616846229d00ffe095a105ad6bcc172030076381a20888d2276f33b10c24ffaa01a30cde9cfad06863f2d6abfe497) (l 0x63ad692205c80c717cddd2e7566600b160f85a09887f403f00e8e81446214bca95a0cdf34c74416f305cbfaa6c6c95a44e911a39f0b87621801913f2e69f5a2e1cfa01f07d0b801a3071713e915f3f41f68d1160e12a9e84e8898001cda0427d680694b041a05f1a12cbda640e6ab8e6f371942918041a637017c684b2f42918 0x1dcd649b345566c54426335a0be4ca938910683445978438252c54a7f255460b7eab5bb5568386055a29120006c3ac9accedc7f0055a29121afa44535018e2f926265d202369901a8677c02c0424537e9bec633008ab5a44eb89ea55025e10e6d569011b4c9180351c2c33b0c78044e1d2274d8705036685376ab480528e931d 0xa9db6406b4f86f35e6761f5ad06c69a683eb8f970287c5a80019da01a103fb1712fd79913af9165cd0018ef523009347c4095b41e6e22a50714c18865803106dcf8f31d3190194620620a0089eed1c9bba5ce81c84ca107a7394583e1688a74e6d000039699d117163d8d3650d7b392a84ca30586055e951b1018d7b4607749f 0x10895a22688625697d083d624465f1a55a9ed104776f06affb4ba76eb4da18f9f5ae66c83bf25347d05d94b97b6dcae33874cf3b116b9da852073004d309c3c06f5611f1ae56cb887d059ab373e6c776cedbc5559bb88b15549243b03583e925d00f90240d649b69043e803e23b50075c7cb8143e00000c5c4bf7c8b2e6800a 0xaaffdbd54adeb280881cd4d270f01bc042226d611f5ae66b4ba76eb4da18fc66a14946a37a43b8aa01172b51bdeea500f3d5a5df3fbaa69a617135c6d59b83eb90af9b53481cc06f1c3c03200426256889a21edd2cedda304da16e9094260036d095bd9f095f66c71303094ec412bff3926cbdbd54adeb29e3a0735349c3c06f 0xedf62cc9a013296b9a6bb9921f3306dc14f4d3a168673f790b4d3db701addb3251b6f552b7aca71734db2e6f294f3d4a740d6037baca7171d7ad36cb9bca53cf5785abce85a18e29b41eb019e32113656d00100043a31a619734e2e212300faed7a2e70d37b56dbac8d817cf9f07d769c68423eec75e4e2facfd104946804ba1 0xb3f53400119855af276fc9f6a8fab47068f604406c893bb63a80c72d632d97f5ee4f1d347e36d3bb4f409aec28b07c2d08c467bc99914c9bdd5449922eba9f1196880004bfbcd500ce8173b76502865286d394bc55e4af71510400011a410199011dd000eed8aa011fba021a79a7171b5c8ddcc449d9d4dccd347ccc7174005c 0xc5c86018a09e52f3958cfccd1f34c0679ea20f9914d1a497810f317c2b16e8349c6053336dd9673dcf91294697c0d34cb8681ff831e36b0b3433d21200152b541d7907e5c4ffaa1f90c7868527474d87f507f84c50de8ba114ca1c00a477e232204afb8e52f7d51668458f8b8ee3aa28dd91c1c384441c6d022295b4f2125) (l 0xbbf221dd91c1c71b4095b50e2caca1db038571f615986c870df15b10578a1a3e442bff7647071c6d0256d3c8b2b06540c2f20628cb9ea6c39e5a7a04d1ebbdc5160f85a1188df40317000a712212450220d95cc71f0b909fb03509486215a683abfe2632bca5ebad4b596120330c2620e8f55ad54014b56976100c10ea840240 0x9e8839dad256251aad1a68482a74a7d26a0ab54045d54a93b65cd0b0ec8eb430d44033e357dd08c4e4e338b8df51e78ebdd546238d4717d187a6591aa841ab76782fc4a63ea9bb81a111b6ef8b26162580195421928d6b2271a0171be80020f8282c000b610d0ff48eb2a96e6a5ea91574d20ad1a496c35b2deae3ab573568a5 0xb5e890cd36021ba863389a6c160858a505ec52ee394c8b9abcf5e929a7e456714502c43065677b50bda09000f8d9ef40059c42c431ded42f4f8d9ef4c3d36d9e8ab4958946ab4120aad2a349a9ea61311b498d54a93f65dd0b0ec8eb430d64038e364ae70d22bd535ab474732a38c2ff3e74239af676d0095fb4044504c2d36d 0xfd2af3b4d3396a54909600910f6928a01009d35a194a16f0040ab5bb62ad26a540f3d8c2c317964d08db45df69652655282a55012db386248c7d9d3664050040010025a5535b366fd8f34231d1c2c92b3211cb8f8d16168460fbdf12b01a7171d6804aedb4a20422a29228a4399b2a36c55b492bfea9dbdc3508a2e88daa63c8 0xb68b76b72f076a073ae9e6beec8fa8aea64ec46a18b9ee048008000820120220420533f6ea89c5c81bfd539f523179107c0e501df42b0da11af9a21d408288c0a60a18a9597554185d6a127243392c038f74086c2c043ff584d1714b11b394e879619b47cd6e35b9d9b35343325cd98900144b4d843170dbf154f4e56fd08db4 0xb6640500431d9509e45cf44888b4845426e5cfad8709c54dd8c75b49d7432f0b0d4472e3fb49c1b91616846242d98c2acca6731a30caa81d570a431384d2da2073aeafbb23e8d9adcb8d1a3fe907addeb79b6b4a3f103a3465d4d1d89aa55194ccb51d4983c619553dda3836680bc8648856e25ee8e570884074a435b8feb934 0x12acb2d71b42adb0450d6da5d75a684821047d279d7a5ff5d4d14f450df9ab69522066bbfbe055a5a8ed6e5c0042c01f5e3d79757300908c18503d19185036d7d3bb9eee5ab49a684802f8847d39325b97eeaf71c9feaa5b296a84dd3becf26858f16847f855a5a8dd18931d950836573d120e16211509b9712da24b3e8cdd9e 0xc029fcd5196211bd2a36fa94467e866d3f25e0d0a704264a20b1d5e6fe105e101984a0e29fbd7df7eab24ed2fa2e3f9aa03d40a5434bf1a0133f53a69b2da82515399a000beaca63e9a8dece3b39ea31be80b8fced2ba9d3b649449154e084c0f3080941c51a030efc5645d9c3517d171f8d49b612d4e114d07d34211353edad) (l 0xcdc06891691ba8615ba9a01dcf7440f085afa5256966dc06992245b164383c0306204629ad2e7c578740dc245a8615ba9a000cfbb1778053f7b6e7268efac9cb57f9593769bd9eb492f68d2cda4ab59dcec45fdd41fe00d4bb61ad4a764cd621ffd52103b8342079fe843d9274b36e3244876f087078060c408dffd4af619d14 0x5dcd5d6c975c8acbbac1ef1d801e555610b0de1181c60b28efc5de497d55c05a17f819406b8bfb9d94a59a98ea5fb27ec3bb01ec01bfc594369ed53955a2f295da622183c294c0d219dd323fbb841a3eccff5256966312c46da597154e842623764ea5c239b849169a02e0d3a0e35ed2c3c41e48faf280cf2299305f546e7019 0x876483de3b1f9d493524039391afa95ce8cce3e47b418172ac2bc1b4477d62c1662efdc980b5ffd611fedfda925e2032d3c1d4207068583fd48126ec65636582d2ccbeb42695baa0310486680829168b821a49b245868ac87bc621d8860f0440b0abff99ed903cc91471456ea814e310486680826d6092c6ece524ba9169102e 0xcac6c97d684d75a2c0e4650ab793f2341f2dd68e462c0add0212859d6815e2c06e9f31ea50108f9aa6eb0298a910d07f9ca48f45cba9d920f78ec7e7524d4900e4e46bea573a3338f91ed0605cab088857fc00b333f2342a67b8815e75a1ba63387a9406300a67bd5a20314a27dd71bc085516f4d8dd5cb9cabb941fd23d1703 0x481a1710c227e62d0d1f2890d0f5842653a952a39a64f95e6497bcfbb177d66680d9a1c2a1aafc5477d5048ca61f9e34a03621068486b71d40a52694243841303039508d697340ddef51e82f06e3a814a4d14ce1ca80cb18b4baa2de9b1bb406c5de014ff6db9c9a4ba21a3be71b11016fed40245341ffb8001011a4ab7155a8 0x576a3d61b42f68175b4b2197b40042366b558535d14a7c3604d0091bf4004e26061ebdb890dbabebc8a07316ec8b6dc8bd3a002da3004bfdaa055cdacc80f9d617dd40bb29741ee4d51fd717df1d7f37faa0beab1a022423036c93a0f3486fed5fadf1a88cbffb50eff1557d00992368fd0712095a19edd45b53e8d050248f52 0x42036ba8890db4eb2133e75ffabfda8b6d4bb04ec09a21b69652fc683fa0d6858fb6bffa006ab7a00201211b37a022452122512420903f4c3ea9bd423c8a6286ca939a0946a180433a7c1f31fec70a5d5094a8bbedc403191001b5a07ccb531c9c5d5094a947621911ea4fa17f85860eea97c2d31d4db654d88b608d80f401d9 0x3a7c4b9ab229178d5221b410d8bd58996b44a8ac8331059b41727ccc2d2fb5b2bcc170ec2419d766ad19340ca27679d00146756051cdad22321f98c76777a51df4a854e60b6d2a1231ec5689056221b68a84f4e90917780cb72e00302e804858b4b039afc6bf5b51eabba022c9e846ceed9c810850a31a472b3e883c88ea4ba5) (l 0x83e25fda6f68ed9fb65ed04c0a51ed5a978a48a482a709286c41e64a0e2984d9e7568427e05998834f22a002c609da38eff0bc250e379f97d17e0bf2501f4a6a8ca7c53baf842b6af1a80e3a6cb31eddd49459171174e3119a0e0d23a09d11b3bee8105ff4cef148f1a01201849a02233e819466cf9ac2692c80ca39ab327a00 0x41ab0d25acc8b4cb062350a4aa671174e14d15565165884a92c9134143e260d00fcbbda5355b712a3e260d29a2abd22960827776cb4ec87b616024e5b45ecf5a067800ca14024e364c880bfc0470c40840309f40a46ad03187da7349c67bda3f67fd97f68dd9f758dd04c0c51fd5b1eeb80406296b2c04aa589636a824b18c85 0xc81d93ccdf6045a048704ac05ee52385ac81d97218f346b624361d547b11710ca8f489f01000446846e8b94834caa8dd9f3492fb605ed27a019807d2b91616846262da7b592da47682da07456d10ca047dd0419c3521d5c155010d8714a65b369c440942a587c4c1a0f229381cd569002981b6fe41d4c8edb5ad3d29ae965141 0xc0770395b01a0d116004beec637825649b35e84384d2fa15514d046b56b4b925740863d9b0131634a842ed24bc0301101902120b675d65f676d9e3696da1b4e314c5bd06949b4430312a95e9ae22c992a3203b842e4705bdae2f05d97c3974ab48b88c3d2e763ad0c38d7440241446263d289a4b682d04948b572405ee52385a 0x95c1708e018cfbf226487b31a3a6885c0772e90c121ec1a4580124e0a0ca268009708e018c39e81dc2172e921ec0e41a0d116004beec63781ef923efc557a204719ea2748026b4b808b96c388641a7292d5d12008cc6ca5ba62fa2293ced0fa6c3934a265b2fa1f14f3a6c3fa00025169708e019c3a6c595c1708e019c39e885 0x9838277c207b8c681b192dc251f5f8eaf97bf9e3217c004ac950ecf2d4dbd237c2827804808cdee40ca1ad069f5b49a023446c6db87229960bd5a19b105f6824cf3a10294eb0094da7445c238bf2b2303508fbde35210390d5bf0dddf01be03f0284822c2d1346ccfa09838a4fb276de8b45a562be25b321906978458917a245 0x869763048b5321377a2cfc1ff87e8dac79d7d06a55e7fcca45545ff640412410d00b9af67cd9ab696da17467d00fd8c00a21b41366f443ff280686135703a6b68ad00f45fd0894ab4d97003415d001c41051a9f4b258270cbef474452e9708e045c5b30c121922125ee196640c928fa745aa48e14baf18d1ed45b3395a83d5f2 0xc35a39cd9a098054f7b0e68008860b7b68446907b3feb3ba5b33e6cfdb4e6d19a132966b0c89557d311bf740736249cad01ebf2c464fa0c1a20f1c4d58443e905a17ea6fbb74966cf7aba496b245b39a6cb94d401bb05eea0fda52d2ed1d94c3607d97f573001aa37a84b46a0d9f767cda6f68bda5f686d0914af4687224047b) (l 0x1eac238992d64b7538d823430d983571d872848e2209840e47005ef7a39787c84cd3f07fe1fa36b1e751bf05f62cae0b847081e03b8609ee92f7c921c44e2477aae14e96ae2e11c033879d46fd6accaa8dda6b68ad0bffd04309ea30e91dcd95e61d91c420b0b9110ca6b8be34eb1934ebcbca6ea97a5a31ced17b446d77b0fe 0xd03a8c8b4cb0620cad7c21a3588139cd220d24be6eb556fd304091135ec902e52da3985fea7ea9bb1ded15b4e6d19a0b78f3a06547b3fed3db476d35b44eb8bf812d4e804c39b0f6808d1bb376cfda09854f5c974a5dac528a42768cec80539740fcf206f709eeb006fa5542326275f962325d27d2a9d177c61d48b07376e84 0x759445668149708e0008094f6d1db4e6d19a17fe35b11696a7ea9bb2aef710368c7a61ee3089557d317b5f472b15914d557a2efbe701eecd7ee80e6eea0fda52d31d1f14cf662d5cf520a9c07b982905e6612838a65766ea1e2f84346960a63ad14ec50b539c42414b1385f3751213f2883584277943d17088a5b492f5a78406 0xcec3509300d184c75eadabf406671d087532d64d926f0337867d77082e1c10016b8abc7a8007c4a1e806012023822c82d642141db77ac03b68d1a59bfcb35605799d86a1266be85dc01a3097ebd1a986804b278b221e04b1c97da416ff91b5c05b1a5d815e66a00740eb18fbd771239e04fa427e89da7e0cec356cc7779c1e2a 0x615ea79ad32906dc9640e71cc2463815d5786c48a344a37a54377a002165409a6415199891fd050585f27ad4e74045a0748a121e18142600070759c4a8ef99b8f98f667d68d0379f7bde37db3c9189d352dd112e40042ca2d646168853484d4b7590230ba8a9b4888185a7bb1d1fc88335ad83b624346939d487522db02b0abc 0x2882c8f3b94221a20e49ed787c4380f0f96cd950ebf5d0218d3505e407b045abe1308c4fba41720066f13db780e7a47ebb838578001f129da01830883f81a58e58d642143f70b58e01db7f977dd1c68d1a5a87a95ed81199b615799d86a12601a309debe9b476863e518f3b456a20eaffb31e8479951e6497d73a0d211eb267d 0x40028e8ad107c736bc020623f5dc1c22af036e3dde8f894ed00cf0808e1df433061241185276bed59a312f31e021d227d1073c2023877db02c809a8dfe10a6b26adf917f92d6da34696666d1da85b8664800eca4eacd5e6761a83c12601a30f96a77b3de863e616a9da380f0f96cd950ec08b330e6c39eb50116af84c2313ee8 0xa1d3c2023877db0228f872defd8dae42df92c33d6a240886ae949d59ac80cbdbccd40874e4e9ef51071e2ea8989f742b6ea5e0103346ee06638120616d66899f129da44b9e1011c3be82482cb71e19920a4eacd5e63c12601a30f96a77a18f8c6616927b5e1f129da380f136543a48ecf13a6b333f5d021306733ebad5b70014))
(n (l 0x6350105c0810963e73022e7ad9a7588d9af6c2c0438b9ef40cfd0a271107031d51dd032a8130a8d91290ea45a0a0b0be6788f4546c480ff5781f53135fc1c123b30005436cc05fb9e57c9f763300ff524d854f044747107c34878605098003544a371b5b8f01354669d9b7432f00deed1e1a3310ccf4e8ed0e3508f68044ac36 0x2da1189d31a93012d04767dd6a147a2a3624af0c4d7f070001c3072c024000116e743480840402900dbbd1e253a176a1db9a47ac908362abf22aea6fb4d88a4ee9ac080721173200dc07b3b92159e080311a38266e039915611739af9d71a6ba71ea2687b86fa01add020e419949626a0f07173de913e1c6e794fba9aef4d532 0x14eaf9426b68d08fdf399f8580012d96000032177146673037a847f7fc0be82dbd951e2bfd34d9348a09e20097502066a0c9650f826d26281d00fd231c22af165136e3c00595d9a7538897d0110602242fd067425d4d743324018d0af4066b364dae684c721cd814d6b1375a841f220f812d6a97efbf0882624b5b87edb82d9 0x443c001547556fe5658fe3107d6beb25acd6b37a02254771558d1e29dd01910bfcc9a6504419ad64740c483e20341fe75159da1b40a42bd03944e96d79381802140284671a38f436898d424638197b01b4688010b8fa373d19b49e869aa2e83da6455bea20e18ed0ba156a75a199200ee839a0d6861a083616858b70b8da2672 0x80d38dfce019c72d21a1a2526804b80dd5002d29907ce67a08940038a3b819693da09281f700d60080e6b39a067d0fa166a8da6f4018317e4381a905e9759cd086c034227275beb26012de2bef40803718d137a4eeee94a17003656268284c337add2544a07be800a2041e8b5a5fcc00e05e29915d3a9a2238fd1669804ab1bb 0x8f150ed45012c2a76d4a1d1df40e548422d43de503db408548e10b0d74d3fcc937f5806ebb238da04a100077c7518f0d72f547d5234a257c26118a2b403f3221b2bbd152c09cf7b6a09f0efa4e4dd725938180a9db5322b2ae42992cf24628ad00fc4e673287d9af4436657678dd0a332c2c0432ab1b42ffc4dac08341ed5276 0x2fe7220e08365e87cd3baa7686bae523815d1cd6895eeb90dc5106c807915c0719f0580167f7b24b529c08ffd3fb4146e7a816d3755de8f3b604035506d5db799d86a2bbb01ea97a1c2e226c001d964e7a4eebf8c41f3996deb2dacf6b3fa2a1a0c6eb491e07478b3bedaf80c4ee8efa062aebd2fba24aeed8da1d38a9446ae6 0x24e4c8033e756020a91bdba1a687a953fcc0a408cd6b983c0293769ccc2a1380326a299b655995c859e5e7551f6648f5d44ed0d3e10f7722d5d01b80f6d0a20b8016f93c1e24d9fd684b81100622029be07039a5af8f5d7436bdd533452d4dd2b11b2c0db33492f52b46c94bd0d3402c585f0984628fdc9ad2ba01f810953a06) (l 0x26cd155e954075d4e869a1e07bb90780e099b99157be503a019273caa7aea1eeb169a84e4dd0f9a03558eb3efa14666f9e8246a668983805dc734a827aeba1b5eeb596582146f6a05ad20e5f86c4d53756059000d5e6761a83e6fa07bf51bbe170f9a03558e9a80183da07b9a0f606808873a497927002733784d65424f2a619 0x60d9b039d2a2504034124d3440008da6097423da8c0cf813492f001743530d0d20a1683e4e10786e2b0502e763112c2d0515f09800fd4bd00dcdd1e1c3da5f6b3d7376c000932bdf2ba9a0324e7956e6ae4b2472f4ff62716c628fa03aea74b5d0d68cd0feca10b4008367013be73777ca3e6f88c03227728dbd95e1f7497359 0xa7530a8ed437b52fdd127a580b6831c92aaa3523ac03d80f6d38ce2e8ed08eceba31017311c3380158c2647a2eb624702af0d6d7f07009172f434872d5d711b4702c235b402e019319ca840c2470c72f472c348001c20339a7436bdd343d5c81f558780de1360301c02c62add8dad35b8f75b404099d8c2e444b0b6bdd39a1c1 0x5d3d5af839da123ef681d14b54f4b857c0eb492f01b89846295d00ff32a57e951b4def4688384679ac5814da3a25351eaa9aeb3a937168b4b2749f1e19993b439c1b976200ae1ced985751449f505dfe5b1938df13b0430d8706cf058645a39bb7476b41c83027a54b4466d49eb40fe3698047411b099d35bb2c4aea68292503 0x42c0d12c91a0d5a35cc1e0085a0270cc1aa0c012bd0401148b8d74b84cf158307aea29324d9a59b740933731488780210ff55e5cc2b3684025ba2ea2878e10b8f0c88cabf30a76c6d033ce324bd0a9628aace7e86a24e047316cefb0b290fd7e004053ec730b29a0da0f432f0c294d98c9cc8205aa8b7e0637afa04a535cc6a7 0xe37bf5a9cdcee6a2d085a191b1c9800804bc7843c9170781490969abb40e9dba719a1e0238988876e978b36cd81fe9adc574361487f5e950191da78cb832a0ab42bd0a74e3033e0ad24bf4496d65a34934db41b60c304f938ac0405030c100fea17432f4eb42057c26295d00fc0374f47872769ddae76bad401fee7006a9d3da 0x107792a698609957e617e819e79927a557a04aeb806003a203cb94886c426b504ab2abb6c6879abe1308c52fa01f95bb4b6957a49784658eda7a27331ed4fa54eb2ba09d1ba71d8db5b6804aadaed3ae4b5b1c9a0355546a4759c6ec28b47370e0ee69b5a864ffb1719a34566c0d9a07f000e08f2478148f35bf32c09dc7198d 0x1bbc8ffabd74a299069745c98005b45f9857a166d46ee22171d0dae44e10ba426906d48149c80648d168e0e018d57889be801955800e88b6721d2b51ccc83b0101410d884d117604e0a31a72927052d31bc4f603d806e1609846297da97696d00fd0070083644c84d7d012842ef40e8644ae61dc40324d9a1c1c031aaf00ea24) (l 0x776401cbdb6a00bac32c2721230107005110d805611f470af39889004e5a98d50bad26865e6378748283c3086c01708fa24b705715e95728637b8807b2f84c533a01f800887ae44d8918e00a202b08fb5e0e1124d821e800abae1d214257e925ee46d91b5ced71b0f68063c57bae2fb9ba0134c6d57a0980cdaba29353eab1a7 0x8a49d11f46cd02d45a067aefb4d6ad7a4849ba883a11a0073bbb804066a72731d7dbc0113aaefb8beadecf5b276c99b256af5b4dedd3abe6cd1a5c497a0222c2f2241349858e9094e0d1c080e3413e979d99f56dd11b54a708e49da6b6e8d5bf478aff5e27a89424ad0390102dda674b09c43c0a4e19f92a134efd29f4232418 0x9b0eccaaaa4d240b4a04b29d86a4758f071913eb5623694ac51320000b5f0ae78e03e470ecf13bbb656b46684a7e2f03ac683508e67e52d8ab3ded5343854025969f3408064235a2f1f59ddd0094da301a3c5abe032db67887c8d00d92cb4430e90611c75bb570d0519e1613a3439f6e2018ef6b629a599496535078227cca8c 0x8b6ecd82368b1d4a78506920fc4070e070eca001324eadda23ec0688000ed119554686e950eeeabde0040678f1606838dd940df106faf39860378cc805f0ee3110e070ecf1406816b465b6d650e08c53874b0d3a19dc2078aeda634b3400a4c91369a05c04cdcc8f04344c185abd1c77776cad5b7570d051b528e4e5f5b2002d 0xdaf42daebcc949361e9a8221bba5380735f85101c523cd185d3188fa62fa61518f057e839d923994c6be4cac5602f35a6d2dbab868cda0647ef167a05b111b5f6d55140b526a4758f071d35a44fad588db4239872f0adc594846cd18026d2e1ab64064446967b31d7dab62501a83c535a44f995019f1e1e6b57c3070eb003817 0xd1f20c51e2a44748e11c28046c875468cc9192bfb460ab545cc09163be5152bbb450892d132793448b9fb1124ef4409790f26450e35b6c34995430a09d0b34e428b1109212ec2092107312506271c149710420a40c809b0222c4049f1002be3fcad0fe24c3f4a30fc352ebec808fa21d6be486baf821b6bdc86daf6219ebd486 0x76b9e9a3660da207629a7e69f1b82e8278d69248dc8b8b8dae26d29b4aed31b99e930d65ad2e9d8de9aae53b3e474e8bf9b3924574e0882d372864d88f13522e4d0db7b333e434c887dd312fef4c0edd4bc9d92e3424b4e492c31052b3e3f4a8d714a4d814a09a149c9a9263155253dd5243e3b48cbad4889c7d213e37480b02 0x1b5bfd1391ed994d0318e213aaf005639a0f900b8e4800a33403415610143a8dacc056e34f42a406863613a25100bb68a78484f0023eb73043a34b415639784041c5c07323c5abdbad03143fe93d179471c81ec91cce600e8d3d34b4e86f2590077a571c08a1cd401a4034fad7716ae6cc4b67840c702bb04db8b43f6e1ee69a) (l 0x5274b448cc680090824491a11c95a44b16bb1ee828c9da536cada072e23b5d5313f1a2e22f201202203244ec95b4a52c6889276ae758e92da0723afb8fb5be934dbba6752268214abd3d90096baa627df45a45c488d001b7347d75ceb0d3d13db61bd6ba0197bdbca61622a74f27c9e3a385669896dd129562b6b46e5a2d3c12 0xfb9469f4d73a5559936241109bd013a4bdc6b48427249d120231a36fed90b492a54593f4d071695c741663edbc74024482124bd927444332248fb41664bd312129844f2ba245a984a6ad38a99ad71d65f5ae8e96031099227d50858a1dd071c9f5c4f3ce4fd90b492a545575c004ce8a7d2b341049c6ded5ceb2d917412a7c20 0xc66341778e6861a162d4d5a6a12e5aac41429e681094c624052d743a279b66364cd12b1622b7414a6878088900523a3e5f18fc4244de850ed518fca971092b9fe99bbc073e5b1d2c6748469f5a847809ccc6c99b8de95bb2368294d0f96b53c1715cb4e4d24b3e7661d711c0041e498d715e43d5cc9e412494b276ca1b59edb 0x13df60063d3a5ad63a33200e95a23188bed02727412f2db4624145f7d0c741c5ffe429a18951d5bb718d21b492d8e8cc803a56bbaa45f393a7bec00c7af4b5a093828863afff4312ddb8c690da0b591344c640b53c98f492f2df46240e5fad6ba4cc58a1ed2b7490bf02c5ea78816c89a0b566b5cb54e7713df3a6a1690df8 0xe35b93b7e1964229e12d4d1d900ba49005d52f0116c74684625fac6a46646449049649849a66ad0c006b0e1ffade008adcc31821b324e67e49bbae6483be2bcc7484784b4740061c250866fbd251249241551bc3ef573d1ff6084f05aae56adbd24eb8da0442f2bae818933a0a3706824e7d6c83ab9a3d447d947694daeb665d 0x319de4e24762129a01d88929197009001b3d20028660345c9400183024da595a3e3ad0634b288a5fbda3a9821c229b634027f66981ddb61be637dca3af39d192dcc83bd208a5a07ef6605528e834d03f812dc8346323b7f66dbdb6348a4025b0da63ee477640667a6c7c6fa7fea93e002a27530e63ead4f41951dde9162fb16e 0xe10c0e41a5dbdb1f507d6eb41857a65926b7545e9cc186523552c6352b61405b492a80250424524e6d5bbafcd219d029b7671d0616e77030cc164024a8601d54b85094397680c3771bd14100ca8601d0018eb4940191cbe71142008a72d3670d0596e34330b998014444c336aa241390010098cb4800b1980b3d24a38f5e2ea0 0x9afc147d3631010a415997d1813c1b02b384458708dc92896de6750896fb73bd08177f6cbdc009068c347071aa3406b57060e33d26b3318e04c83b3498a660ebf3b6b81196ad5e66531343c86e56f68da35a8cb50ad3318c849a6f309d252831a49461698cc042022562396157036a28e62910048e94004325a9d6ab48098073) (l 0x31fe9553e5800e6fa01888979adae866e1fbc3b876a2792ed9ba63ee7ba2d68a61155bd8d6874635d8da0ba3201cd8bb71ed8e2f8487678d01936328d1d7f05d9e349ea0326c3400220e6e3da847e67aa938454424bbd8a3432b1be8a6636c810e49d5b1a2e1299b5427714c158814d4a6012206800e2185ea17b95b3f9cfc71 0x6b1e6d21018c13dd15fa87e924ddfa512afe958d41b8b6a7ba5a696580c8c91d5bc3a564013aa407f08bb19682619858bc9b6868a94b3d28b3f1d5c1f18e345663b7445dfc0bff70f400737d15a9250b9a60514e36d73235a042da97491509589689709d7a532e6573685d1649901ae83ba757a1b9905d19053374e83bb65659 0xf2c9259bc745a67cb7177cde2f9301309b8cadd79f67ed209452a72f9a16b82ca18be9bb29674f565bc665e86152e583172c02ce36975e6da2368554caef35bcce7934c041690ac8069c86367934c05f49006b61ac2df4bff3a785aec0ed04923093310c2855458b4b527df2ed2c75e3805af4ad081b64230fc9917c64d07943 0xdaf3ada8cee3bb4e69a3f544c9eadfa59e8bd1192e0d13ec0ba023f1e8fb07edafae6eb99a00bfb1c1b95b7f6d49a392e76e37b566a6cb404cea31b53ea3fa4271cacfa0e4af5887c8d6f9ccb7f6b90b08e0a57ce9ee6fa8aea2db8d6e4fbb67b0e3ed33b54ea60f09ae20126801247511b934d71b08469430ba859727dfcd1a 0xe6f01855084ed3b55ffc6769edabb72f7abed57aec6b93a296c4fa5deb99a493a57d9e68a1a002e4696bb14ea74e01a686909d5368a824f537b6559e53250444a378aa389b566d3bb56eb91a28ec4db7fe9b0e4e53fa547d90441721812d608a9740269ddab755df40c9bdaa744cae5ea70d5da67eb8fa5a6c0ba81ed9546c06 0x426043883a1b53ee3da68ed3fb57e90ad5f41d53d2a5d48f484e7476a8da9b4bc9cbda9b67368354838abe88567474ea60ead86c1d4bae5687157d09dad01d4c42b123ce8ee73b5368b4d39cc94110555bc0c0acabe8ea62158eadd1d46b71ed68075f1e95eb02bd275cfdc42a6dc7754afd4f448ae56d47a30f886b57841443 0x217b1811191edacb6a3dacf54474ed85b6dedcb124d2f9a08aabd31063c8b4d4da934d8642b4664be6f3f92bd310007cf6f3b90dd497430a223403cea6914904859440b536d51a2a6a80753061440b536d51a72b121f8c417afe690ec03653bd53bf19b3e2d6013566d5da0009d454ae7ea809a7ba8eb99ba66808c29b6e6ac9 0x1b18ab3443e021a3a77b6b1daf22bf4a02f9813eab7500da8b4542836082220b43fd835a7c94001009b2bc8f4a8ab3623abf5d2dad76b3dd535146b3df4213b5dd73f4045c5f49b6088d86d806e7a347f40889ca23ac34125d4d7576acd83744b7076fc6e968cec82582de9d53bc0a74fd35b617db7f6a4dad354646e48ea0dd) (l 0xa464227013d186e19a37213b209151f2dd9dad350b71c9247885e809ace96d6c2f60fdadb6cac27ff43b50d74f75ed8637d06767500daaacdb48c844e8c34a0b1b62c7449d3d02b86346c71b5fa308cf3373573b83459d8bb707df62b5dab7410400548527d822361b601b9e8d1fd0227536acdd1283b482632c71e35bab0d01 0x6c39288684ec86610d2f768dd80b859d4ab54210d84b4866bc8a87576b8d57bf3ada6f760d051011531979367698d692f458ccd49f654738da675a4a081b909d904c1bb0130a9a75ec5fae9ed6da633bb3a95e8e48a842f1dfa75ec21ac369811d5ce9eebdb5a6923d674b4fadad5e6b0db6c47575048c2d554806a4fb9b6e71 0xaa88caccd5402eeaf22a0beb92be34ab84f4045d8d8776e5de0c1a452a032012043ec014d75aa92002b87239a3d3f05e93406d0170048ec8b7a543c7a13b22959ab71353f62daeb418450a022002033ec010d73aa822a1e5a34efa3c052442227535a5454db9cec06826c65b31e15b5ced6fb0dedc7a0b2032eb6a9c808fc140 0x7b74ebb9a07237e9f1a2a089d566e7fa9a6a15aee6d7bb10edd3af1698cfec57daad220f80ec0041045aa057886824804800c31a0320138a6d89a20bcd4830023676ae646795017742fb35204f031ac6abce5000880c94004f59da20b810a37fb36d7da057106dd1a30ec6db87e840bb7b0542c50410398db4c2d16f692d8536 0xceebdf602641652bd009ac36c0d57977b5e9d25041e2325c1914eb1b6d0dafb40ae22dbab463d8e3711dadf42441455c4007d4ecca1139eadb3f4addd97512d3c2f51bd3e489a52fd369ba2110b21518363f4b8dccddcc8f0e153433b0be908a55b817a5c5031fa0a3244c1572a0316c6faf169058c2cf46ecfa333d7baf4e9d 0xc088c3149de800bddaf16edbb61efb15e685c83ca5fa0535a6d89ab3313eddfad7b019d7f468d8f7716dacce2e1520c0012390094eb61bd59fabc861d2536cdb0b6bbd0b10715910210197b743e8eaef824934eb65c3832648f4eb65c38884066c6daf225364af218a4df568f7ab441e31f48c844e5c1a3bdc5f769dc4b6bfd5 0x414ab0fa883622d1509640840a567e7c74a243442456c45ca32e9280836368f5e896bcba073a46d53a7576e1a4a242f11d1f7b316c96b812a04a3eab1d6ca478c9b5e49eebe1a5025330fe800ec6223275bb7ed8bb5f686483ca63b5b6bc9bec044d8dab536beae778ee99b55ed114de997a48242f11d1f3b316316c3db5e58 0x1c2142092843c45a42b57d3d9b0a7c74fea5599faf3ec59b7a6824822e61eb88800e9fb576d000a28a6e95b55ead2e0235ced93ab8204252233ec43b21699db9334f6854c616800804d5ba7eec03c2230c50bd4c2d4a77e0a0460a9a03edc7506f2e116aadfc33f00ec0640e5e6d8af6f3df62c8d231f38d7b371ad0d90995b9) (l 0x8e868d0119f3e60b2712b988f4084eb63cd97dde98937182a90318cc43e0612bdf82811a03e8139edd2f12d117aadfc33f1b1e626887c33f0148c5536d5a7c946bdc87b8e6b8de092002013b2ec5bb7aeb8be0a29ae82cd85a1d3ec054d75affed93b656ee7af46ae4804a6ba23b50f4aa604e2c9ca121d94c8148d1b21ee37a 0x23135f6f3d3f750dd5349300d0c51c6b0dac76b3db7f76edda75ecd5e938b2790192510ce602b26576803ab76b63862f539d5a7c06b5ad88ec28db65eb590d0014e374fd7af582cb4403229d4f6b2d35b51a6f33cf4046ded429db76afdac3578408979d82000565e62f5e3e011853d374b2537dd3b49e7d5ef9a791a056b474 0x483dd8b57e49a95286293ad2698199ffdbef5edd281021001d87482d5f1011a23645ba26a393b205174e06c623aa05e9ea291569854b32ace14ca20cc96660817a7a8a455a6152ccab3e3237991d75a2abaa93519632907fbd661913818625dbd1b9d6ee467680252afdd0747adf9d71bcb07324004025e33f16df582d39d2d9 0x250349274d0015bac80b2c62b884be49e4b69aa6342dc0bd86c0013b947148136b602d807762d3874d080b4628b68b2c6360014094f346c47148100968cbf7225d48d7b97bf4a44d0736f4f04d4d2136a7dd8f764ddb340c40473360180b4bc7181ad8548088cd67698374e2ca240a402442cec761d34f6bd4ef46c479367400 0x23b86be3bb2ea00b21a6e7425a01bc753e7a0627c27838f6e7d3c6852b6e828b10be5a0180c8d5025170ecd18d2a9e8098f8e955fa0260e1281ad0457512265a23a960fadc635262f5a8da3347c22a4a158c0ead076960904d0e0051057002da34041780f5f2d1454093414a40186c35751851c5205ebd36b602d00e01de4ca 0x6314034037d77e6ad8b8d43d3a131a37bbd403da03579ea2c1693409a09594ad6c1469479c4f679dabf4f271fd78d0c56ed021629059df74e64dee31a03d81850b541d09a7e149d4316b94614710015274024756507734819956d4a1ab36056452f40dc556d73d8b85fb631a93018033c301ca800804a93a3343ab283a36300e 0xfcc2fb0aedcbb73683493558e46e8b694bd930369b82f9073a1c23aad5fafd996e01344710e68232ec8a42df1c0faed9bb52f4d01ba2da66b82563f3ea2e0337390e56fd345d43d1b098a822e2c8a42df1c0fcd5391a05b4362c942be7d2c827ca9df764dde35e34395bf55ef82b6e4d001009411387592d3f17d341840a67ad 0x586df009568524ec2ba4230c92289902370c088d0c4cd5b58a6b64d268fbe9f0ce5ac03a85a3fb1cecb931d3cb8f1c8a28a4cc95aad6eb8aa4183efa7c28439714a2ad8537ea00da5a100720038ced65a702c0ebc6892ba693959041c7d8658b88321185e4607886b2f8a4fba1fb934a0ee67a6f27b338ecddac06e31a882841) (l 0x1d1d30534c0d5482f77c74084333a9409adf586dc7b579d54bc0a48ea68f94d76bd579c0c5fcd099a0759a4039db46a52e514d8602be091661dfb5e34b19a30c25ace9bae708b658601cb78ddf351852252452859471883348a41167fb80661aa78cc44e6514572e8703968b273d2529b112520596942de6ebafc6c33ac920f3 0x28e4bb8f6c91a197c3bb4b580f18c97610d4c134d2e4d8680306f14ad9421b2f811e52a52693400013b4221186a4c8a4326947d5c9971e39d87f647993f75c1a98e001e0c1341d7d7265c78e762ab87f647993f75c49a0c05ad4a7e110acee46e63864ef82b2abdb143985677d9d3439698b3b9041910972e89044365f42d471 0xad5ca5e804edfbb6ed07b99912fbdebfda112852cf21520e34f43626459e37844814b16710099821221da7eb4c263cba13418493877572b4b5001429e2741cb7fd18278d1c6b7d1117bd5f7575d21ab80e0232c2c5cfdb946b3ba5459d375ce111e52a6769ea81063b936256f677d272fb1c001cfdbce806e0338c421a69a5c9 0x48d89929f2a9b09a0338f1d9e74705344846b420cb31acf3b3b692dc0950e69e4db55e914bc28308ae74f4a1a063000c7db9aea3cb26833344555dcb113c0e66bd1b94320690013c9bd21d98cae3af848a1cd00dda0679d84f61fd87754ea04fc7da022385406e6ba8f2af7a3daa534007768269a466493a1ccc6f1db89035ce 0xab9701cd291b1446929ba669fafecb3c69c29235dee53a6fb40c9eae771c598ce30e1f888d0a69264beefbb99aa55a2753d803621d0b97ff403001009081e4bcf746bfc62c2d8ed26126adb152862ba84de4be403df34c44245a0752d7ff620d0010790b1381b1863749661fddb0076cf6b3ba3144166026e25e201c3ba20703 0xa748ebe9529b30169654d6a23ea1ce65a52339ad320021928050d6de70808b250a74a04c9ba5130068060129a3a6e80cc505089a2769489e8302aa8060129c2633b89fc06a54a64800ea9a02300eb48e45b0229c2ffb30ac9234568c6afdb5de9396e18ded00117b3c7b266b2bfa4fb124c515446b415b9642213787b20832bf 0xcbbc1f8de92c9aa7318d4ebebb13e703893431fd8e21d70a2c2932e5fb1039184133d9d4bd1d5c005e34a9afb4ba682d0cb3c08aca45629ad74bd1abb0cb4a5c526359ddccf5d312361af80d80f5a873ad4a10d1009222f39225fc9cd4a56bd1ae95da5f202d128c0133f04e5242959500a18b0dd32e155ad7ba456f269e0746 0x64a56a9011001813623d90f73bd4a90d92cadc59b7cb2749f19916ecc20b390b7b4a24d105f3ced21338dd0c1f0c4524f9f69bc29305c584484c34d04c0c2f716f8efd2439184b0bc86ad8cf469f8a7ec4f42e6804cb2693d49aa4952baa01430a42980e521dc69c45a9f34948649f37a4699d7c8771f8c45ab26a9cc5998d4c)))
open T8 in private def ad1 : T8 := (n
(n (l 0x90a948048009a778ef2db04e810ed9ec008800d921b204328692930184e5ba59527a878814e6dacae92c9d89cfc01a0da1d20420224a25f3b6eb29a67275273f006e1f0001c2182032012bc4b023fb658be06e1b141e860781f8cafaa028933ce9bd5acd33168c67e673589dcaf543115a7cd3ebd4376cdd8cbc4bea8a529aaa 0x29a851ea72033c46a1db156966918dce5726352ea948e01276b861e06305eb70888878824aa8404e7b0568209e4ed514894c8388558e5a280226833010139698ca865b580cc64f350caa4b6a356052aefcfdbd23d522d0ed1cdcf1cf8916e81dd57772d720c66ec10cc2a51500cd4691d02948e28d5a9f3c6d11010e10392eaa 0x6d27b249806a5200711b156949e852922198711a8d0130194a71bb9eedda6d27b201a94800199a88714c140194a949ecac9d03ec3bbbfe9c56ec56b441a035f81dae17456a83d019d43329a322a9ed02ac72d14200f35afe08d5195295c178e80da017208b6a1d07babeee9a652002652043037217b49d27a0724579269e25f5 0x493d34e260ed36998030720043e477e3314e77d3416f9129109061e5f40451063420bb28aea82b73d44d68c3ed740ed16fc85284a94fa105e806a970a1508666a3404c06529c6ee7bb769b49ecc3bb8ce8985229520d32a5a0bb0a6511250666a299be7301e621994b21a5725d529a8661c46a3404c179e994a71a023b9eedda 0x12872cd6a7151bbbdec07486c1ba01c41a982702a1efba08128a22b731ccd066d551bba4284aa8d1d4afb49ecc06878c6ec421c66965a8ca9cc1bb17ec1db03e80618fc41ac255412998bf46b65bbb71d84adb372d3f137100c89f541f6d8bc8bffca2b321abaae894677763d59fe803f10437dd3e2883489780f808ab6fdd5 0x40c77bd8934033a1deb406452512698f6fb548486b522c2b996b8a42ad2086f5aac229f511b821a15f6d98f4454e631dd3779af209149164a2ea2340265c7738290d0a5c52d29956c8a842c71169c8ef1a22b50baa1ab0862e9539c6c21ae12272042012882cdee695e58874e2777d15991267a95c0010ad935c1d447b7e6fe6 0x4755452de28ad009b383529794cea8445db19e9b8d096613739515a6a598d4a748612da6b41c4568097f910ad30469b2f4f02915ca0d5c52e687d6eb73ad50c45631a890cff35a916578adccb5c5292f9cef580552bc06d6703efc85f55395415599e9b27633d0118436032ba991694d0428dd14c20612d5afcea75ed59fdc6 0xe8cdf921ab2c220a04ab428cb5ca864899799b79872094e8ce89d4c9cf351cf8535ca45668ed50ccaa6e1f9443729d11a022a1eb8e64a62ac31a6e73a0325c5d0ccab19d31b4768a884481cebfab5f800810c27ae434de83cea953139cb5e77a00303e97d54e55055655a67a6c9d8cf4046038434f32ba9854c8a0124a6837d9) (l 0xa8cd50c2a56673fd885c23a3b4a4bbadca962635d8c2da7759400f51db0c0ebf4f4c332a4ea0c2dae726154d9cfb4568ceafceba1d59440b0b5be0d03f102ca57565003c35f295f9e511b46e90524d1bd2210c000ba865b3e0e6347ea879ee866a428999977dd161492c65a324e5703f295cfc7635565161206c99fa33687d08 0xcd8e3636d0090013afaf4932e36d2ce8fdd2b3e2c71bbc5d8507c6baaa3ce5ba225827cd46e201617da7f4c4a897fc8856983b8a93696a48da1a78148ca6a0955ca0e537410990193c9dff45c4456df768cd50c2a53856673fd342ac4df22a8ac0c71bbc0e55d8a927832da7d735fbb1cd14e2a21beab85f45c69fd099019115 0xaa188ac6c5e6361bd7611910b9e2f77bd039e0f4776151b98507432d18e35d80655a55e56656a40a403786b42c742d15a35ada8ffeeace280999153c741d02b93fd7d9882e499d576b2af82cf145098b7639d8df45e428788dde34084e4b0c2c5ce54d1b2c2e6bc42f927d285f444fa3f5f9eaca57dd14b54d4c34516c514062 0xdd16b3763cd312b41b7d6cfebf9b2307fa54814da9bad2ed60d330093488132c0020128a6808ed93b891a43a6653e9a57690d5012774eaa805a4f563da8257102930bb535dae01d20a029b5375a5daed45013d9f73440005d400901115ab5b5dc3c08aed9d3329f4d2bb4868664ee9d5500b49eac7ab379dae032aa2b7289e87 0x106834aad50540b0b5d103a4ccccb53572d4cdde9a3d0c5d05647988b19a2f114b311a3d5176eeb1024c60410e3777dd241e2fd42f6fac0c700000683e2f4f9d332be6d16b43a4570eebb886c8649a14124033f9e1746840279ad5c753377a68b7f88f770ed7691998bb48ac345a0d0c149a061943dbbac43dc615a57159100f 0xae95d001f0d72c4095d24c0065af34a607aa41d2b2ca20cd32670fe1dea41dc4b7106ab5a97465ceaf438835e24384d6a01a08f11ac9506143ad37bceea469a2022372c9810f6d080c08328da9a21131a6b9a9b259d29b5576e57622fd90363edc3b436590a0871fbbfe82c8f50d8d301d2a06dfa675d1f744d5d15d987b4387 0x6bf54ad0a10c297df717035aa9da45b9020014e98d208dfc0a4d44c0036a863ef8126be20232d79a5303d5116806843c56b2d410101e4b782d07144ad3ba063cfea469c20423923246321331b50201f3c8ef03a885a73621d000d8a01a0cf13a38348014d1c0797e00533899db04abaaf7031752f640810642b4d98d13864cad 0x77626d000e2a01926e1fc8faf7222218fc71a883c768f4d43a08028890f2dbc36848800c8da672643f830512500081880049bd89c1403a83410049e57785d08929f625db7360bd48d3e40e40970090110218df50e78dd1e1329312ee8e2ad6eb5db9169d2b03126bd48dc880820223ca6f09b6de8006f500d0c78cd1d94e1ca2) (l 0xc8daa773e0183aa5a0830acca231a28cd39b557765119682a46394b92456f9804862ec332d79a2274c0f50008200b2483a84824f49b13ebe08949c9797de1f426639d449e3f47c540baa988e689f3736af554bbc9ebf4dbd20678669f2564d869d5e21a1ab1ca86af56a5804a7c988ee7c6e9989949597e0c14199ad4b67039b 0x80ad89c14ae8aac66a06e341bba2734c469cd8e2f88d189d51135aa7740a4cc63aba5b7a0a45da5b4648c836bd6f649a5b2ae0223ae91b574bb204857486c4ba6c55f5c0a65193218b6a401065c14473ace0a45b547552d1196a9f6dd682a396a2d40ad3fa29b1fd0e6a3900001aa5e49c91a053025389265057ee080c225b26 0x775700b187750818ce6abd2843c10c0cf318cbb2c42ad2a032d74c058ea3b0eea11398c6446ea91cd58657a7a9d465c486187a6d14f97c56257eaf931d69fbfcb6a09a08731bc46850d23b146c4da6d5a8f403451e4347e569760900168a830898af9b383bd00c81d189380016f6c91a3a201863ebd4a8ef2bb617a9681eac8a 0x5d4e200063aa3796d8a3585d00e3bd2011641824a1d3a804c98918a672d44198080617788ddf3692d8a7475759ab0ba9c41c231b0bb1469008b21803112ea1fb146889546d31b12ea1fab4fb0c8ebfd56afcb10d25b14e807e0820c800f33a745e2742a5f448047844e5765ccb4eda774e2ac181fc662556fa7505c25dd69dd8 0x980d9b10033f6680a91cd6a9dd0d4a6342898426529f7395c9ea59fc2b64d70749c46847fa00731a31a0daa1ad2e3eb1e556479cd2d9d8a43a538aa9d18e1089b510d50c0f78f7516d59943f629d0c0034613e2f4fac728ebbecb20f01156b2ca2ba00229a10e3d349ea109048a0a908accae4f506c856c9ae0e94463edc5f5b 0x2ec214c57afc2422292cc2c828b68049000c30db19990c68021c6ef22dbd42ccb1489998433a5e401c189a208373b54ed59bccebb9d89eadfb6642130d5c35b5009a31f6a17c8b6fe6b324a4c8a1faebea49716f4fab23ce68ddf01a2483130100b056b4775341689b6d603722e4012b5195b15b95c98fb526607683a2d94cd 0x544bc0d6c546d31d82716ebf8cdbbb26af8d45a2b2b23aaea46a72d8eb38cd28c680480c8a4910fbaca723bb5b5219573da51305a388645459a594517d011e77795d0016312b292b48bd3ab1d3a806e753673056b60c5eb97227b7844cdf20dc95a2031c4018f8b24d29b4de8a640112e19f71280a28cc0b42c3ed35bc568260 0x6082b735523a2aad4d0ff2cd2b33ab6f45ace338a33a04202200388492552ef397c87635d5775aa9ae54e202d300b18b20877c98746baed4ba9259b99336a5d08cec62924c2102bf7bac005ca801d2cce4832c4175576a5d3b193008cafd24f8007badca954d9336d09b916de95d6ba724196e1b9a7d56b38901cae806eab46f) (l 0xe0ba1b615dc0d705080c5d0eb53ef852e2cca20b46176410ed0b7c8deae0c2ba0d7718d0db762554e2a817ce511e9a7105ef357051bd052561c0c2bff913068100d224335f144cf320397da9345a567f42b551009990d410f6a795552861e36096718015a1e8f4025c5700148d525b3d5ab67357d23115967946b40a4066a6d8 0xc1c4f00422a50f35a497f5fa492d029a54cad37ab47000806e2e20820d40446079bd0315d9c0c024104e0bbc86e95441d66f76b3652728633d29e16a30ca8a900176a426045a459e403499e67490506a9855b9c4c104128048bcf35a05381a3baba2002072c6312efe68aef7ba8de820815001171e6740840c5f46e3132d8ec6 0x410aa043ceeaf4e060330828da012322d520a20030432acae0abdb4c6abb546c8549148c8a7d172c92cc2ce22f20821140646279cd0395e1c0c0441240049465b9577754da9f642a447e434e2c59659a59428f79262d7577651da9f798d9e191157b71019a5b955994740fe5ea375ba0d57350ed650f6a795a8c3286c8196995 0xd3079ede7f4145a65a85ae521d0611a12698398db7de6ef2ee2f778e0a54d62f961d003109ca00d2e79dd43aa71466bb2d5d196b177dc9e20daa48dd5303d50624c2ec243abe204298420a3e808fe6012360c49f95943e2865000b58b4ca41a0821940a46679ed04905963bb964c37dc4afeca7b3e3243d8e92c8c0a6d5d80 0x5a0b207fa61a012986804b98824a7c820f77a082a0e824c75a08370681cdc1a063706814dc1a04390e80ced9a023d9e804f67a003ef71d5c78c5eac5aa00013940eb779478704374af2e169cbc09c78a0317a31a95f2aea45abf205308291a032b45256f67a2ebff0002ca1fd4faa194013d17f9808af0e260827550ea885031 0xa65938f6e5d001071061022e4ef6d46b400595dd0e4ae61d51997f7e0623582a80e45cf58a6734d960d39e1e54968265dbfb486e40fdfe96b53fe54902bb7b41c4185b1f4fbbdf63276aada3b55a77299664ad97f434feb77b4d011039443e24d3ab6834e2d0290195a5e9383b79bd952db9a0d20b29932fecbda102012966aa 0x998b668d23594c56ce03a0aa4b9423662df8388de5e35a3d813627d6516716d9a4741647dfe7b65aa0020a20f2072233d23aca299ecc7b81eef1410fd681484c98de10212209208259bdcfa02206272e850bf3a145bc4c93b0ec25b4c507e800a53a022cbecb14e4db7b40242440e42241e41a56dea0f4cad5c1aaf68fd60bdc 0xc402211213242455b14eae6d9d557e8911dec73b43e99dab8357e8f586ac6af891146c73a1ab675705b57e99db43e9091569a5ca7aba2244b3ab8205f43fec16b98f5e142633ab160ba9aed27acf20021021221120126963d750d60bdc13534da4b59c492d5880041e422402664d84f56deab7691de0356bef1100fc28a10d00) (l 0xe9f5acb400435682387b6acb59dd5cdae3d212eed08d6e609e59d98cd62763ed012acb6eedcea8259bc8bfe8b7518f1223cd099355c046ead009c97406696d5cda455880842a428587d212c137d36af473ecb772ed5cc046e9d823afddac74356001a575a255882440642847ad0a6357958bdd6a51b086e0da9b6d29ad02496a 0xb0576c9617b053078c69e90cc25b344b8c83486c84c840807e002d1ec33b1fe80480885081c868860d312a8858497856c81aa8ec31b1f6800a63a172062132143e9a38dffad6efc2d59eb4fbe0399d74ee61ab05c27539d54aab1697d5ccf36d230be858814adcc13cb3b319ac4e8095ddade45ff412d99639f0f6d7f684c98d 0x55d0510f10b90b10d9f878e8e82344aa6972d5ba1b0890f10e9099639da09c65578bae6ac2c82f8d8de2a8c75a45ae6a4a9adbcb4f370cd53da42dadb47def591ebda8d82d8d2d9ae96b18ea18f74e85870435a182373800c81b22680880c864834870854838820a67b4b511416711b5aec85b85ea77b4ceb288b90b3c6af269 0x348688548dced4ec3fb22eb6cb5cb68ba4810800884848850888864808851755b19ec69ada2d62db3b7eba0c67b9d5c6ed75b4f6874870806e00388680480c88487c860854c16d5ce9c14eec3bada20a34e50110e10590d9189937d831955e4cb4626271a0c66494cb76882f82056af3a0007a8d8cb5b05a85b25cc69cd4fb5 0x19d342c402672d00104105191b42c4eb696a228841217365628d7636dcea4b90e90f153be49d91b43565c2804f1fb5e6814884b8af896a85b50680086c83887cfc6df1707cc99ec19df13643a8c79d1dab41520d2e1fbb7cc9d49301c4331b3a1e33408b90b3c6af275bb250531bbb0570580d21321a2e2fe23b0671d1c166a1 0xe102911bd7a4e6d2eda18a20df33452b718194d587eb69bf8627af0302697ff87ea78dc6abeeef209335d780496ef277b024de044faa7381489c88cb87ea86ab8f80edf9a1241d20621e229218f845485e65ac9702d0a95ade4ddf4340243644040ac4e40a4157009c5440844a573d9f452418f001019f8f84a406676d0c101 0xd1d4e7a8a9a2d78199fd92b021171d5270124e5b04d11d8bfe6f248f571d162631129029011149547c0e549f45f6fdd139059019051119041649031197c5c44440045e40245441040643841240440c4027b5d0015e13e23a58ce9bdd3b791ae8e76ffdbe3404e5994f1db25e92eda18a20df3344478a4f080ef919b6d9fb70fd 0x1c400549758dce01710f1bff46658653c6fb44e41044a41240841e42c0f1159069041579dc5f009441e13f08a0110e990b1410093b9c248384004026bca3021b20a200298491ed07ade4af71ad7569825ae8216a07428a41d90f529d11d80e82165c7582704d6f201248f59fd5f99ae80445247bf4cfcad029433cebd8628b37) (l 0x31bd189021291c047e56019001051791f938204e81091710315a7d0770090cbc3af1c9d4af1d5c5448be189021285c24404561614940c204164cef181c06400547f189c12f119d904184004bb60f90218ab4684 0 0 0 0 0 0 0) z z)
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
private theorem check_0 : checkRange allData 752 0 (BR.at allData 0 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_1 : checkRange allData 97 752 (BR.at allData 30 126) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_2 : checkRange allData 87 849 (BR.at allData 67 1010) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_3 : checkRange allData 85 936 (BR.at allData 105 125) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_4 : checkRange allData 114 1021 (BR.at allData 143 571) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_5 : checkRange allData 73 1135 (BR.at allData 181 694) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_6 : checkRange allData 84 1208 (BR.at allData 220 385) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_7 : checkRange allData 121 1292 (BR.at allData 257 313) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_8 : checkRange allData 85 1413 (BR.at allData 294 308) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_9 : checkRange allData 84 1498 (BR.at allData 333 341) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_10 : checkRange allData 78 1582 (BR.at allData 372 81) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_11 : checkRange allData 84 1660 (BR.at allData 411 130) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_12 : checkRange allData 150 1744 (BR.at allData 449 916) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_13 : checkRange allData 83 1894 (BR.at allData 488 226) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 320000000 in
private theorem check_14 : checkRange allData 72 1977 (BR.at allData 527 739) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 752 0 0 0 h check_0
  have h := step 97 752 30 126 h check_1
  have h := step 87 849 67 1010 h check_2
  have h := step 85 936 105 125 h check_3
  have h := step 114 1021 143 571 h check_4
  have h := step 73 1135 181 694 h check_5
  have h := step 84 1208 220 385 h check_6
  have h := step 121 1292 257 313 h check_7
  have h := step 85 1413 294 308 h check_8
  have h := step 84 1498 333 341 h check_9
  have h := step 78 1582 372 81 h check_10
  have h := step 84 1660 411 130 h check_11
  have h := step 150 1744 449 916 h check_12
  have h := step 83 1894 488 226 h check_13
  have h := step 72 1977 527 739 h check_14
  have hlast := h 2048 (by omega)
  have hzero : multiLits.get 9 2048 = 0 := by decide +kernel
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

end OMA.E107H3R1H3R1H4

open OMA.E107H3R1H3R1H4 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H3_R1.H4]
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

