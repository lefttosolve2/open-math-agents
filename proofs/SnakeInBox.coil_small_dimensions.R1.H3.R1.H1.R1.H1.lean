import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

namespace SnakeQ7H1

private def C : List Nat := [0, 1, 2, 4, 8, 16, 32]

private def fullMask : Nat := 18446744073709551615

private def nbr (u : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 u)
  (Nat.lor (Nat.shiftLeft 1 (Nat.xor u 1))
  (Nat.lor (Nat.shiftLeft 1 (Nat.xor u 2))
  (Nat.lor (Nat.shiftLeft 1 (Nat.xor u 4))
  (Nat.lor (Nat.shiftLeft 1 (Nat.xor u 8))
  (Nat.lor (Nat.shiftLeft 1 (Nat.xor u 16))
           (Nat.shiftLeft 1 (Nat.xor u 32)))))))

private def killNbr (av u : Nat) : Nat :=
  Nat.land av (Nat.sub fullMask (nbr u))

private def hasBit (av v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight av v) 1) 1

private def fourDist (d3 d2 d1 d0 : Nat) : Bool :=
  !(Nat.beq d3 d2) && !(Nat.beq d3 d1) && !(Nat.beq d3 d0) &&
  !(Nat.beq d2 d1) && !(Nat.beq d2 d0) && !(Nat.beq d1 d0)

private def nextSym (sym d : Nat) : Nat :=
  match sym with
  | 0 => if Nat.beq d 8 then 1 else 0
  | 1 => if Nat.beq d 16 then 2 else 1
  | _ => 2

private def dfs : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | rem + 1, u, avC, avN, d3, d2, d1, d0, sym =>
    let avC' := killNbr avN u
    let step (d : Nat) : Bool :=
      let v := Nat.xor u d
      match hasBit avN v with
      | false => true
      | true => dfs rem v avC' avC d2 d1 d0 d (nextSym sym d)
    match fourDist d3 d2 d1 d0 with
    | true => step d3 && step d2
    | false =>
      step 0 && step 1 && step 2 && step 4 && step 8 &&
      (match sym with
       | 0 => true
       | 1 => step 16
       | _ => step 16 && step 32)

private def initAv0 : Nat :=
  Nat.land (killNbr (killNbr fullMask 0) 3)
    (Nat.sub fullMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.lor (Nat.shiftLeft 1 1) (Nat.shiftLeft 1 7))))

private def initAv1 : Nat :=
  Nat.land (killNbr (killNbr fullMask 0) 1)
    (Nat.sub fullMask (Nat.lor (Nat.shiftLeft 1 0) (Nat.shiftLeft 1 3)))

private theorem dfs_root : dfs 40 7 initAv0 initAv1 0 1 2 4 0 = true := by
  decide +kernel

private def swapBits (a b x : BitVec 6) : BitVec 6 :=
  if ((x &&& a) != 0) != ((x &&& b) != 0) then x ^^^ a ^^^ b else x

private def ValidSwap (a b : BitVec 6) : Prop :=
  (a = 8 ∧ b = 16) ∨ (a = 8 ∧ b = 32) ∨ (a = 16 ∧ b = 32)

private lemma swapBits_xor {a b : BitVec 6} (hab : ValidSwap a b) (x y : BitVec 6) :
    swapBits a b (x ^^^ y) = swapBits a b x ^^^ swapBits a b y := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert x y <;> decide +kernel

private lemma swapBits_invol {a b : BitVec 6} (hab : ValidSwap a b) (x : BitVec 6) :
    swapBits a b (swapBits a b x) = x := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert x <;> decide +kernel

private lemma swapBits_memC {a b : BitVec 6} (hab : ValidSwap a b) (x : BitVec 6) :
    (swapBits a b x).toNat ∈ C ↔ x.toNat ∈ C := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert x <;> decide +kernel

private lemma swapBits_prefix {a b : BitVec 6} (hab : ValidSwap a b) :
    swapBits a b 0 = 0 ∧ swapBits a b 1 = 1 ∧ swapBits a b 3 = 3 ∧ swapBits a b 7 = 7 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma swapBits_high_closed {a b : BitVec 6} (hab : ValidSwap a b) (x : BitVec 6) :
    (swapBits a b x = 8 ∨ swapBits a b x = 16 ∨ swapBits a b x = 32) ↔
    (x = 8 ∨ x = 16 ∨ x = 32) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert x <;> decide +kernel

private lemma swapBits_16_32_props (x : BitVec 6) :
    (swapBits 16 32 x = 8 ↔ x = 8) ∧
    ((swapBits 16 32 x = 16 ∨ swapBits 16 32 x = 32) ↔ (x = 16 ∨ x = 32)) := by
  revert x; decide +kernel

private lemma swapBits_inj {a b : BitVec 6} (hab : ValidSwap a b) :
    Function.Injective (swapBits a b) := by
  intro x y h
  have := congrArg (swapBits a b) h
  rwa [swapBits_invol hab, swapBits_invol hab] at this

private structure BadPath (p : Nat → BitVec 6) : Prop where
  p0 : p 0 = 0
  p1 : p 1 = 0
  p2 : p 2 = 1
  p3 : p 3 = 3
  p4 : p 4 = 7
  hEdge : ∀ i < 44, (p i ^^^ p (i + 1)).toNat ∈ C
  hSame : ∀ i j, i < j → j ≤ 44 → i % 2 = j % 2 → p i ≠ p j
  hChord : ∀ i j, i + 1 < j → j ≤ 44 → i % 2 ≠ j % 2 → (p i ^^^ p j).toNat ∉ C
  hNo5 : ∀ i ≤ 39, ¬ [p i ^^^ p (i + 1), p (i + 1) ^^^ p (i + 2), p (i + 2) ^^^ p (i + 3),
    p (i + 3) ^^^ p (i + 4), p (i + 4) ^^^ p (i + 5)].Nodup

private lemma BadPath.map_swap {p : Nat → BitVec 6} (hp : BadPath p)
    {a b : BitVec 6} (hab : ValidSwap a b) :
    BadPath (fun i => swapBits a b (p i)) := by
  have hpre := swapBits_prefix hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.p0]; exact hpre.1
  · rw [hp.p1]; exact hpre.1
  · rw [hp.p2]; exact hpre.2.1
  · rw [hp.p3]; exact hpre.2.2.1
  · rw [hp.p4]; exact hpre.2.2.2
  · intro i hi
    rw [← swapBits_xor hab, swapBits_memC hab]
    exact hp.hEdge i hi
  · intro i j hij hj hpar heq
    exact hp.hSame i j hij hj hpar (swapBits_inj hab heq)
  · intro i j hij hj hpar hmem
    rw [← swapBits_xor hab, swapBits_memC hab] at hmem
    exact hp.hChord i j hij hj hpar hmem
  · intro i hi hnd
    apply hp.hNo5 i hi
    have hmap : [swapBits a b (p i) ^^^ swapBits a b (p (i + 1)),
        swapBits a b (p (i + 1)) ^^^ swapBits a b (p (i + 2)),
        swapBits a b (p (i + 2)) ^^^ swapBits a b (p (i + 3)),
        swapBits a b (p (i + 3)) ^^^ swapBits a b (p (i + 4)),
        swapBits a b (p (i + 4)) ^^^ swapBits a b (p (i + 5))] =
        ([p i ^^^ p (i + 1), p (i + 1) ^^^ p (i + 2), p (i + 2) ^^^ p (i + 3),
          p (i + 3) ^^^ p (i + 4), p (i + 4) ^^^ p (i + 5)]).map (swapBits a b) := by
      simp only [List.map_cons, List.map_nil, swapBits_xor hab]
    rw [hmap, List.nodup_map_iff (swapBits_inj hab)] at hnd
    exact hnd

private lemma normalize_8 {p : Nat → BitVec 6} (hp : BadPath p) :
    ∃ q : Nat → BitVec 6, BadPath q ∧
      (∀ i < 44, (q i ^^^ q (i + 1) = 16 ∨ q i ^^^ q (i + 1) = 32) →
        ∃ j < i, q j ^^^ q (j + 1) = 8) := by
  classical
  by_cases hEx : ∃ i, i < 44 ∧ (p i ^^^ p (i + 1) = 8 ∨ p i ^^^ p (i + 1) = 16 ∨ p i ^^^ p (i + 1) = 32)
  · let i0 := Nat.find hEx
    have hi0 := Nat.find_spec hEx
    have hmin : ∀ j < i0, ¬ (j < 44 ∧ (p j ^^^ p (j + 1) = 8 ∨ p j ^^^ p (j + 1) = 16 ∨ p j ^^^ p (j + 1) = 32)) :=
      fun j hj => Nat.find_min hEx hj
    rcases hi0.2 with h8 | h16 | h32
    · refine ⟨p, hp, ?_⟩
      intro i hi h1632
      refine ⟨i0, ?_, h8⟩
      by_contra hle
      have hge : i ≤ i0 := Nat.le_of_not_lt hle
      rcases Nat.lt_or_eq_of_le hge with hlt | rfl
      · exact hmin i hlt ⟨hi, Or.inr h1632⟩
      · rcases h1632 with h | h <;> rw [h8] at h <;> exact absurd h (by decide)
    · have hab : ValidSwap 8 16 := Or.inl ⟨rfl, rfl⟩
      refine ⟨fun i => swapBits 8 16 (p i), hp.map_swap hab, ?_⟩
      intro i hi h1632
      have h8' : swapBits 8 16 (p i0) ^^^ swapBits 8 16 (p (i0 + 1)) = 8 := by
        rw [← swapBits_xor hab, h16]; decide
      refine ⟨i0, ?_, h8'⟩
      by_contra hle
      have hge : i ≤ i0 := Nat.le_of_not_lt hle
      rcases Nat.lt_or_eq_of_le hge with hlt | rfl
      · rw [← swapBits_xor hab] at h1632
        have hhigh : swapBits 8 16 (p i ^^^ p (i + 1)) = 8 ∨
            swapBits 8 16 (p i ^^^ p (i + 1)) = 16 ∨
            swapBits 8 16 (p i ^^^ p (i + 1)) = 32 := Or.inr h1632
        rw [swapBits_high_closed hab] at hhigh
        exact hmin i hlt ⟨hi, hhigh⟩
      · rcases h1632 with h | h <;> rw [h8'] at h <;> exact absurd h (by decide)
    · have hab : ValidSwap 8 32 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      refine ⟨fun i => swapBits 8 32 (p i), hp.map_swap hab, ?_⟩
      intro i hi h1632
      have h8' : swapBits 8 32 (p i0) ^^^ swapBits 8 32 (p (i0 + 1)) = 8 := by
        rw [← swapBits_xor hab, h32]; decide
      refine ⟨i0, ?_, h8'⟩
      by_contra hle
      have hge : i ≤ i0 := Nat.le_of_not_lt hle
      rcases Nat.lt_or_eq_of_le hge with hlt | rfl
      · rw [← swapBits_xor hab] at h1632
        have hhigh : swapBits 8 32 (p i ^^^ p (i + 1)) = 8 ∨
            swapBits 8 32 (p i ^^^ p (i + 1)) = 16 ∨
            swapBits 8 32 (p i ^^^ p (i + 1)) = 32 := Or.inr h1632
        rw [swapBits_high_closed hab] at hhigh
        exact hmin i hlt ⟨hi, hhigh⟩
      · rcases h1632 with h | h <;> rw [h8'] at h <;> exact absurd h (by decide)
  · refine ⟨p, hp, ?_⟩
    intro i hi h1632
    exact absurd ⟨i, hi, Or.inr h1632⟩ hEx

private lemma normalize_sym {p : Nat → BitVec 6} (hp : BadPath p) :
    ∃ q : Nat → BitVec 6, BadPath q ∧
      (∀ i < 44, (q i ^^^ q (i + 1) = 16 ∨ q i ^^^ q (i + 1) = 32) →
        ∃ j < i, q j ^^^ q (j + 1) = 8) ∧
      (∀ i < 44, q i ^^^ q (i + 1) = 32 →
        ∃ j < i, q j ^^^ q (j + 1) = 16) := by
  classical
  obtain ⟨p1, hp1, hsym1⟩ := normalize_8 hp
  by_cases hEx : ∃ i, i < 44 ∧ (p1 i ^^^ p1 (i + 1) = 16 ∨ p1 i ^^^ p1 (i + 1) = 32)
  · let j0 := Nat.find hEx
    have hj0 := Nat.find_spec hEx
    have hmin : ∀ j < j0, ¬ (j < 44 ∧ (p1 j ^^^ p1 (j + 1) = 16 ∨ p1 j ^^^ p1 (j + 1) = 32)) :=
      fun j hj => Nat.find_min hEx hj
    rcases hj0.2 with h16 | h32
    · refine ⟨p1, hp1, hsym1, ?_⟩
      intro i hi h32i
      refine ⟨j0, ?_, h16⟩
      by_contra hle
      have hge : i ≤ j0 := Nat.le_of_not_lt hle
      rcases Nat.lt_or_eq_of_le hge with hlt | rfl
      · exact hmin i hlt ⟨hi, Or.inr h32i⟩
      · rw [h16] at h32i; exact absurd h32i (by decide)
    · have hab : ValidSwap 16 32 := Or.inr (Or.inr ⟨rfl, rfl⟩)
      refine ⟨fun i => swapBits 16 32 (p1 i), hp1.map_swap hab, ?_, ?_⟩
      · intro i hi h1632
        rw [← swapBits_xor hab, (swapBits_16_32_props _).2] at h1632
        obtain ⟨j, hj, hj8⟩ := hsym1 i hi h1632
        refine ⟨j, hj, ?_⟩
        rw [← swapBits_xor hab, (swapBits_16_32_props _).1]
        exact hj8
      · intro i hi h32i
        have h16' : swapBits 16 32 (p1 j0) ^^^ swapBits 16 32 (p1 (j0 + 1)) = 16 := by
          rw [← swapBits_xor hab, h32]; decide
        refine ⟨j0, ?_, h16'⟩
        by_contra hle
        have hge : i ≤ j0 := Nat.le_of_not_lt hle
        rcases Nat.lt_or_eq_of_le hge with hlt | rfl
        · rw [← swapBits_xor hab] at h32i
          have h1632 : swapBits 16 32 (p1 i ^^^ p1 (i + 1)) = 16 ∨
              swapBits 16 32 (p1 i ^^^ p1 (i + 1)) = 32 := Or.inr h32i
          rw [(swapBits_16_32_props _).2] at h1632
          exact hmin i hlt ⟨hi, h1632⟩
        · rw [h16'] at h32i; exact absurd h32i (by decide)
  · refine ⟨p1, hp1, hsym1, ?_⟩
    intro i hi h32i
    exact absurd ⟨i, hi, Or.inr h32i⟩ hEx

private lemma hasBit_land {a b v : Nat} (ha : hasBit a v = true) (hb : hasBit b v = true) :
    hasBit (Nat.land a b) v = true := by
  unfold hasBit at ha hb ⊢
  have ha' : (a >>> v) &&& 1 = 1 := Nat.beq_eq.mp ha
  have hb' : (b >>> v) &&& 1 = 1 := Nat.beq_eq.mp hb
  apply Nat.beq_eq.mpr
  change ((a &&& b) >>> v) &&& 1 = 1
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc, hb', ha']

private lemma killNbr_mask_ok (u w : BitVec 6) (h : (u ^^^ w).toNat ∉ C) :
    hasBit (Nat.sub fullMask (nbr u.toNat)) w.toNat = true := by
  revert u w h; decide +kernel

private lemma hasBit_killNbr {av : Nat} {u w : BitVec 6}
    (hav : hasBit av w.toNat = true) (h : (u ^^^ w).toNat ∉ C) :
    hasBit (killNbr av u.toNat) w.toNat = true :=
  hasBit_land hav (killNbr_mask_ok u w h)

private lemma initAv0_ok (x : BitVec 6) (h0 : x ≠ 0) (h1 : x ≠ 1) (h7 : x ≠ 7)
    (hc0 : (0 ^^^ x).toNat ∉ C) (hc3 : (3 ^^^ x).toNat ∉ C) :
    hasBit initAv0 x.toNat = true := by
  revert x h0 h1 h7 hc0 hc3; decide +kernel

private lemma initAv1_ok (x : BitVec 6) (h0 : x ≠ 0) (h3 : x ≠ 3)
    (hc0 : (0 ^^^ x).toNat ∉ C) (hc1 : (1 ^^^ x).toNat ∉ C) :
    hasBit initAv1 x.toNat = true := by
  revert x h0 h3 hc0 hc1; decide +kernel

private def symInv (p : Nat → BitVec 6) (k sym : Nat) : Prop :=
  match sym with
  | 0 => ∀ j < k, p j ^^^ p (j + 1) ≠ 8
  | 1 => ∀ j < k, p j ^^^ p (j + 1) ≠ 16
  | _ => True

private lemma nat_beq_false_iff {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · exact ⟨fun _ hab => by rw [Nat.beq_eq.mpr hab] at h; exact Bool.noConfusion h, fun _ => rfl⟩
  · exact ⟨fun hc => Bool.noConfusion hc, fun hne => absurd (Nat.beq_eq.mp h) hne⟩

private lemma fourDist_iff (d3 d2 d1 d0 : Nat) :
    fourDist d3 d2 d1 d0 = true ↔
      d3 ≠ d2 ∧ d3 ≠ d1 ∧ d3 ≠ d0 ∧ d2 ≠ d1 ∧ d2 ≠ d0 ∧ d1 ≠ d0 := by
  unfold fourDist
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff]
  tauto

private lemma bitvec_toNat_eq_iff {x y : BitVec 6} : x.toNat = y.toNat ↔ x = y :=
  ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

private lemma xor_cancel_mid {a b c d : BitVec 6} (h : c ^^^ d = a ^^^ b) :
    a ^^^ d = b ^^^ c := by
  have h1 : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc b b c, BitVec.xor_self, BitVec.zero_xor]
  have h2 : (a ^^^ c) ^^^ (c ^^^ d) = a ^^^ d := by
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc c c d, BitVec.xor_self, BitVec.zero_xor]
  calc a ^^^ d = ((a ^^^ b) ^^^ (b ^^^ c)) ^^^ (c ^^^ d) := by rw [h1, h2]
    _ = ((a ^^^ b) ^^^ (b ^^^ c)) ^^^ (a ^^^ b) := by rw [h]
    _ = ((b ^^^ c) ^^^ (a ^^^ b)) ^^^ (a ^^^ b) := by rw [BitVec.xor_comm (a ^^^ b) (b ^^^ c)]
    _ = (b ^^^ c) ^^^ ((a ^^^ b) ^^^ (a ^^^ b)) := by rw [BitVec.xor_assoc]
    _ = b ^^^ c := by rw [BitVec.xor_self, BitVec.xor_zero]

private lemma xor_eq_left_cancel {a b c : BitVec 6} (h : b ^^^ c = a ^^^ b) :
    a = c := by
  calc a = a ^^^ (b ^^^ b) := by rw [BitVec.xor_self, BitVec.xor_zero]
    _ = (a ^^^ b) ^^^ b := by rw [BitVec.xor_assoc]
    _ = (b ^^^ c) ^^^ b := by rw [← h]
    _ = (c ^^^ b) ^^^ b := by rw [BitVec.xor_comm b c]
    _ = c ^^^ (b ^^^ b) := by rw [BitVec.xor_assoc]
    _ = c := by rw [BitVec.xor_self, BitVec.xor_zero]

private lemma dfs_sound (p : Nat → BitVec 6) (hp : BadPath p)
    (hSym1 : ∀ i < 44, (p i ^^^ p (i + 1) = 16 ∨ p i ^^^ p (i + 1) = 32) →
      ∃ j < i, p j ^^^ p (j + 1) = 8)
    (hSym2 : ∀ i < 44, p i ^^^ p (i + 1) = 32 →
      ∃ j < i, p j ^^^ p (j + 1) = 16) :
    ∀ (rem k avC avN sym : Nat),
      k + rem = 44 → 4 ≤ k →
      (∀ m, k < m → m ≤ 44 → m % 2 = k % 2 → hasBit avC (p m).toNat = true) →
      (∀ m, k < m → m ≤ 44 → m % 2 ≠ k % 2 → hasBit avN (p m).toNat = true) →
      symInv p k sym →
      dfs rem (p k).toNat avC avN
        (p (k - 4) ^^^ p (k - 3)).toNat
        (p (k - 3) ^^^ p (k - 2)).toNat
        (p (k - 2) ^^^ p (k - 1)).toNat
        (p (k - 1) ^^^ p k).toNat
        sym = true →
      False := by
  intro rem
  induction rem with
  | zero =>
    intro k avC avN sym _ _ _ _ _ hdfs
    simp [dfs] at hdfs
  | succ rem ih =>
    intro k avC avN sym hkr hk hAvC hAvN hSym hdfs
    have hk44 : k < 44 := by omega
    let dBV := p k ^^^ p (k + 1)
    let d := dBV.toNat
    have hv_eq : Nat.xor (p k).toNat d = (p (k + 1)).toNat := by
      have hx : p k ^^^ dBV = p (k + 1) := by
        dsimp [dBV]; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      calc Nat.xor (p k).toNat d
          = (p k ^^^ dBV).toNat := (BitVec.toNat_xor _ _).symm
        _ = (p (k + 1)).toNat := congrArg BitVec.toNat hx
    have hbit_next : hasBit avN (p (k + 1)).toNat = true :=
      hAvN (k + 1) (by omega) (by omega) (by omega)
    have hAvC' : ∀ m, k + 1 < m → m ≤ 44 → m % 2 = (k + 1) % 2 →
        hasBit (killNbr avN (p k).toNat) (p m).toNat = true := by
      intro m hm1 hm2 hpar
      exact hasBit_killNbr (hAvN m (by omega) hm2 (by omega))
        (hp.hChord k m (by omega) hm2 (by omega))
    have hAvN' : ∀ m, k + 1 < m → m ≤ 44 → m % 2 ≠ (k + 1) % 2 →
        hasBit avC (p m).toNat = true := by
      intro m hm1 hm2 hpar
      exact hAvC m (by omega) hm2 (by omega)
    have hSym' : symInv p (k + 1) (nextSym sym d) := by
      cases sym with
      | zero =>
        change symInv p (k + 1) (if Nat.beq d 8 then 1 else 0)
        by_cases hd8 : d = 8
        · have hbeq : Nat.beq d 8 = true := Nat.beq_eq.mpr hd8
          rw [hbeq]; simp only [ite_true, symInv]
          intro j hj h16
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjk
          · obtain ⟨j', hj', hj'8⟩ := hSym1 j (by omega) (Or.inl h16)
            exact hSym j' (by omega) hj'8
          · rw [hjk] at h16
            have hdbv : p k ^^^ p (k + 1) = 8 := by
              apply BitVec.eq_of_toNat_eq; exact hd8
            rw [hdbv] at h16; exact absurd h16 (by decide)
        · have hbeq : Nat.beq d 8 = false := by
            cases hb : Nat.beq d 8
            · rfl
            · exact absurd (Nat.beq_eq.mp hb) hd8
          rw [hbeq]; simp only [Bool.false_eq_true, ite_false, symInv]
          intro j hj h8
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjk
          · exact hSym j hlt h8
          · rw [hjk] at h8; exact hd8 (congrArg BitVec.toNat h8)
      | succ s =>
        cases s with
        | zero =>
          change symInv p (k + 1) (if Nat.beq d 16 then 2 else 1)
          by_cases hd16 : d = 16
          · have hbeq : Nat.beq d 16 = true := Nat.beq_eq.mpr hd16
            rw [hbeq]; trivial
          · have hbeq : Nat.beq d 16 = false := by
              cases hb : Nat.beq d 16
              · rfl
              · exact absurd (Nat.beq_eq.mp hb) hd16
            rw [hbeq]; simp only [Bool.false_eq_true, ite_false, symInv]
            intro j hj h16
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjk
            · exact hSym j hlt h16
            · rw [hjk] at h16; exact hd16 (congrArg BitVec.toNat h16)
        | succ _ =>
          trivial
    have hstep_ok : ∀ (step : Nat → Bool),
        (∀ d', step d' = match hasBit avN (Nat.xor (p k).toNat d') with
          | false => true
          | true => dfs rem (Nat.xor (p k).toNat d') (killNbr avN (p k).toNat) avC
              (p (k - 3) ^^^ p (k - 2)).toNat
              (p (k - 2) ^^^ p (k - 1)).toNat
              (p (k - 1) ^^^ p k).toNat
              d' (nextSym sym d')) →
        step d = true → False := by
      intro step hstep hsd
      rw [hstep d, hv_eq, hbit_next] at hsd
      have hk1 : k + 1 - 4 = k - 3 := by omega
      have hk2 : k + 1 - 3 = k - 2 := by omega
      have hk3 : k + 1 - 2 = k - 1 := by omega
      have hk4 : k + 1 - 1 = k := by omega
      apply ih (k + 1) (killNbr avN (p k).toNat) avC (nextSym sym d)
        (by omega) (by omega) hAvC' hAvN' hSym'
      rw [hk1, hk2, hk3, hk4]
      exact hsd
    dsimp only [dfs] at hdfs
    set step : Nat → Bool := fun d' =>
      let v := Nat.xor (p k).toNat d'
      match hasBit avN v with
      | false => true
      | true => dfs rem v (killNbr avN (p k).toNat) avC
          (p (k - 3) ^^^ p (k - 2)).toNat
          (p (k - 2) ^^^ p (k - 1)).toNat
          (p (k - 1) ^^^ p k).toNat
          d' (nextSym sym d')
    apply hstep_ok step (fun _ => rfl)
    cases hfd : fourDist (p (k - 4) ^^^ p (k - 3)).toNat (p (k - 3) ^^^ p (k - 2)).toNat
        (p (k - 2) ^^^ p (k - 1)).toNat (p (k - 1) ^^^ p k).toNat with
    | true =>
      rw [hfd] at hdfs
      simp only [Bool.and_eq_true] at hdfs
      have hne := (fourDist_iff _ _ _ _).mp hfd
      have hno5 := hp.hNo5 (k - 4) (by omega)
      have e1 : k - 4 + 1 = k - 3 := by omega
      have e2 : k - 4 + 2 = k - 2 := by omega
      have e3 : k - 4 + 3 = k - 1 := by omega
      have e4 : k - 4 + 4 = k := by omega
      have e5 : k - 4 + 5 = k + 1 := by omega
      rw [e1, e2, e3, e4, e5] at hno5
      have hd_in : d = (p (k - 4) ^^^ p (k - 3)).toNat ∨
          d = (p (k - 3) ^^^ p (k - 2)).toNat ∨
          d = (p (k - 2) ^^^ p (k - 1)).toNat ∨
          d = (p (k - 1) ^^^ p k).toNat := by
        by_contra hnot
        apply hno5
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, not_false⟩
        · rintro (h | h | h | h)
          · exact hne.1 (congrArg BitVec.toNat h)
          · exact hne.2.1 (congrArg BitVec.toNat h)
          · exact hne.2.2.1 (congrArg BitVec.toNat h)
          · exact hnot (Or.inl (congrArg BitVec.toNat h).symm)
        · rintro (h | h | h)
          · exact hne.2.2.2.1 (congrArg BitVec.toNat h)
          · exact hne.2.2.2.2.1 (congrArg BitVec.toNat h)
          · exact hnot (Or.inr (Or.inl (congrArg BitVec.toNat h).symm))
        · rintro (h | h)
          · exact hne.2.2.2.2.2 (congrArg BitVec.toNat h)
          · exact hnot (Or.inr (Or.inr (Or.inl (congrArg BitVec.toNat h).symm)))
        · intro h
          exact hnot (Or.inr (Or.inr (Or.inr (congrArg BitVec.toNat h).symm)))
      rcases hd_in with hd3 | hd2 | hd1 | hd0
      · rw [hd3]; exact hdfs.1
      · rw [hd2]; exact hdfs.2
      · exfalso
        have hbv : p k ^^^ p (k + 1) = p (k - 2) ^^^ p (k - 1) := bitvec_toNat_eq_iff.mp hd1
        have hch : p (k - 2) ^^^ p (k + 1) = p (k - 1) ^^^ p k := xor_cancel_mid hbv
        have hkk : k - 1 + 1 = k := by omega
        have hmem : (p (k - 2) ^^^ p (k + 1)).toNat ∈ C := by
          rw [hch]
          simpa [hkk] using hp.hEdge (k - 1) (by omega)
        exact hp.hChord (k - 2) (k + 1) (by omega) (by omega) (by omega) hmem
      · exfalso
        have hbv : p k ^^^ p (k + 1) = p (k - 1) ^^^ p k := bitvec_toNat_eq_iff.mp hd0
        have heq : p (k - 1) = p (k + 1) := xor_eq_left_cancel hbv
        exact hp.hSame (k - 1) (k + 1) (by omega) (by omega) (by omega) heq
    | false =>
      rw [hfd] at hdfs
      have hdC : d ∈ C := hp.hEdge k hk44
      simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hdC
      simp only [Bool.and_eq_true] at hdfs
      rcases hdC with h0 | h1 | h2 | h4 | h8 | h16 | h32
      · rw [h0]; exact hdfs.1.1.1.1.1
      · rw [h1]; exact hdfs.1.1.1.1.2
      · rw [h2]; exact hdfs.1.1.1.2
      · rw [h4]; exact hdfs.1.1.2
      · rw [h8]; exact hdfs.1.2
      · rw [h16]
        cases sym with
        | zero =>
          exfalso
          have hbv16 : p k ^^^ p (k + 1) = 16 := BitVec.eq_of_toNat_eq h16
          obtain ⟨j, hj, hj8⟩ := hSym1 k hk44 (Or.inl hbv16)
          exact hSym j hj hj8
        | succ s =>
          cases s with
          | zero => exact hdfs.2
          | succ _ =>
            have h2 := hdfs.2
            simp only [Bool.and_eq_true] at h2
            exact h2.1
      · rw [h32]
        cases sym with
        | zero =>
          exfalso
          have hbv32 : p k ^^^ p (k + 1) = 32 := BitVec.eq_of_toNat_eq h32
          obtain ⟨j, hj, hj8⟩ := hSym1 k hk44 (Or.inr hbv32)
          exact hSym j hj hj8
        | succ s =>
          cases s with
          | zero =>
            exfalso
            have hbv32 : p k ^^^ p (k + 1) = 32 := BitVec.eq_of_toNat_eq h32
            obtain ⟨j, hj, hj16⟩ := hSym2 k hk44 hbv32
            exact hSym j hj hj16
          | succ _ =>
            have h2 := hdfs.2
            simp only [Bool.and_eq_true] at h2
            exact h2.2

theorem refute {p : Nat → BitVec 6} (hp : BadPath p) : False := by
  obtain ⟨q, hq, hSym1, hSym2⟩ := normalize_sym hp
  have hAv0 : ∀ m, 4 < m → m ≤ 44 → m % 2 = 4 % 2 → hasBit initAv0 (q m).toNat = true := by
    intro m hm1 hm2 hpar
    apply initAv0_ok (q m)
    · intro h; exact hq.hSame 0 m (by omega) hm2 (by omega) (hq.p0.trans h.symm)
    · intro h; exact hq.hSame 2 m (by omega) hm2 (by omega) (hq.p2.trans h.symm)
    · intro h; exact hq.hSame 4 m (by omega) hm2 (by omega) (hq.p4.trans h.symm)
    · rw [← hq.p1]; exact hq.hChord 1 m (by omega) hm2 (by omega)
    · rw [← hq.p3]; exact hq.hChord 3 m (by omega) hm2 (by omega)
  have hAv1 : ∀ m, 4 < m → m ≤ 44 → m % 2 ≠ 4 % 2 → hasBit initAv1 (q m).toNat = true := by
    intro m hm1 hm2 hpar
    apply initAv1_ok (q m)
    · intro h; exact hq.hSame 1 m (by omega) hm2 (by omega) (hq.p1.trans h.symm)
    · intro h; exact hq.hSame 3 m (by omega) hm2 (by omega) (hq.p3.trans h.symm)
    · rw [← hq.p0]; exact hq.hChord 0 m (by omega) hm2 (by omega)
    · rw [← hq.p2]; exact hq.hChord 2 m (by omega) hm2 (by omega)
  have hSym0 : symInv q 4 0 := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [hq.p0, hq.p1]; decide
    · rw [hq.p1, hq.p2]; decide
    · rw [hq.p2, hq.p3]; decide
    · rw [hq.p3, hq.p4]; decide
  apply dfs_sound q hq hSym1 hSym2 40 4 initAv0 initAv1 0 rfl (by omega) hAv0 hAv1 hSym0
  have h01 : (q 0 ^^^ q 1).toNat = 0 := by rw [hq.p0, hq.p1]; rfl
  have h12 : (q 1 ^^^ q 2).toNat = 1 := by rw [hq.p1, hq.p2]; rfl
  have h23 : (q 2 ^^^ q 3).toNat = 2 := by rw [hq.p2, hq.p3]; rfl
  have h34 : (q 3 ^^^ q 4).toNat = 4 := by rw [hq.p3, hq.p4]; rfl
  change dfs 40 (q 4).toNat initAv0 initAv1
    (q 0 ^^^ q 1).toNat (q 1 ^^^ q 2).toNat (q 2 ^^^ q 3).toNat (q 3 ^^^ q 4).toNat 0 = true
  rw [h01, h12, h23, h34, hq.p4]
  exact dfs_root

end SnakeQ7H1

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1.H1 := by
  intro p p0 p1 p2 p3 p4 hEdge hSame hChord
  by_contra hNo5
  exact SnakeQ7H1.refute ⟨p0, p1, p2, p3, p4, hEdge, hSame, hChord, fun i hi hnd => hNo5 ⟨i, hi, hnd⟩⟩
