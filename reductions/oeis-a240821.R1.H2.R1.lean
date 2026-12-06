import OMAReductions.R_oeis_a240821_R1

-- Reduction oeis-a240821.R1.H2.R1 of step oeis-a240821.R1.H2
-- Credit: @magnusbjorklof

namespace OMA.R_oeis_a240821_R1_H2_R1
open OMA.S_oeis_a240821

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/reductions/oeis-a240821.R3.H2.R1.lean (via LTS Wiki).
-- The integer trajectory and affine machine are adapted from @LRC07 and @AlexxRussell.
private theorem extendTrajectory {n k : ℕ} (hk : k ≤ n) (h : Immortal n k) :
    ∃ F : ℤ → ℤ, (∀ i : ℤ, 1 ≤ i → i ≤ n → F i = i) ∧
      (∀ i : ℤ, n < i → F (i-k) < i ∧ F (i-n) < i ∧ F i = F (i-F (i-k)) + F (i-F (i-n))) := by
  obtain ⟨f, init, step⟩ := h
  let F (i : ℤ) : ℤ := f i.toNat
  refine ⟨F, ?_, ?_⟩
  · intro i lo hi
    have eq := init i.toNat (by omega) (by omega)
    dsimp [F]
    omega
  · intro i hi
    have q := step i.toNat (by omega)
    obtain ⟨x,y,z⟩ := q
    have p : (i - (k:ℤ)).toNat = i.toNat - k := by omega
    have r : (i - (n:ℤ)).toNat = i.toNat - n := by omega
    dsimp [F]
    rw [p,r]
    have a : (i - (f (i.toNat - k) : ℤ)).toNat = i.toNat - f (i.toNat-k) := by omega
    have b : (i - (f (i.toNat - n) : ℤ)).toNat = i.toNat - f (i.toNat-n) := by omega
    rw [a,b,z]
    omega

private theorem machine (K N T : ℤ)
    (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-(N)) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-(N)))) :
    let v := fun p : ℤ × ℤ × ℤ => p.1*K+p.2.1*N+p.2.2*T
    let R := fun i u => F (v i) = v u
    (∀ i, 1 ≤ v i ∧ v i ≤ N → R i i) ∧
    (∀ i z {a b c d x y u w}, N < v i →
      R a x → R b y → R c u → R d w →
      (i-(1,0,0),i-(0,1,0),i-x,i-y,u+w) = (a,b,c,d,z) → R i z) ∧
    (∀ i {a x}, R a x → i-(1,0,0) = a → N < v i ∧ v i ≤ v x → False) := by
  intro v R
  have sub (a b : ℤ × ℤ × ℤ) : v (a-b) = v a - v b := by simp [v]; ring
  have add (a b : ℤ × ℤ × ℤ) : v (a+b) = v a + v b := by simp [v]; ring
  have ek : v (1,0,0) = K := by simp [v]
  have en : v (0,1,0) = N := by simp [v]
  refine ⟨fun i h => init _ h.1 h.2, ?_, ?_⟩
  · intro i z a b c d x y u w hi ha hb hc hd h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    unfold R at ha hb hc hd ⊢
    rw [sub,ek] at ha
    rw [sub,en] at hb
    rw [sub] at hc hd
    rw [(step _ hi).2.2,ha,hb,hc,hd,add]
  · intro i a x ha h1 h
    subst a
    unfold R at ha
    rw [sub,ek] at ha
    have z := (step _ h.1).1
    rw [ha] at z
    exact h.2.not_gt z

-- A row records an affine index and its value, using coefficients of k, n and T.
-- Seed rows use the initial sequence. Other rows combine the four earlier evaluations
-- needed by the recurrence. The final row contradicts the strict lookup bound at T.
set_option maxHeartbeats 12800000 in
private theorem middle (K N T : ℤ) (h0 : 0 < K) (h1 : T < 16*K+N) (h2 : 16*K+5*N < 2*T) (h3 : 3*T < 22*K+8*N) (h4 : T < K+4*N)
    (F : ℤ → ℤ) (init : ∀ i : ℤ, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K))+F (i-F (i-N))) : False := by
  obtain ⟨s,e,stop⟩ := machine K N T F init step
  have r0 := s (-16,0,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r1 := s (-15,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r3 := s (0,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r4 := e (-15,0,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-14,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r6 := e (-14,0,1) (-15,0,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-13,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r9 := e (-13,0,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-12,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r11 := e (-12,0,1) (-14,0,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-11,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r13 := s (3,0,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r14 := e (-11,0,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r11 r12 r13 r3 (by decide +kernel)
  have r15 := s (-10,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r16 := e (-10,-1,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r12 r15 r2 r3 (by decide +kernel)
  have r17 := e (-10,0,1) (-24,-2,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r14 r16 r7 r12 (by decide +kernel)
  have r18 := s (-9,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r19 := e (-9,-1,1) (-10,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r16 r18 r15 r3 (by decide +kernel)
  have r20 := s (15,2,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r21 := e (1,1,0) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r22 := e (-9,0,1) (16,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r17 r19 r20 r21 (by decide +kernel)
  have r23 := s (-8,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r24 := e (-8,-1,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r19 r23 r8 r3 (by decide +kernel)
  have r25 := s (-24,-3,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r26 := e (-8,0,1) (-23,-2,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r22 r24 r25 r16 (by decide +kernel)
  have r27 := s (-7,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r28 := e (-7,-1,1) (-9,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r24 r27 r18 r3 (by decide +kernel)
  have r29 := s (16,1,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r30 := e (16,2,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r20 r29 r2 r3 (by decide +kernel)
  have r31 := e (2,1,0) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r21 r8 r2 r3 (by decide +kernel)
  have r32 := e (-7,0,1) (2,2,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r26 r28 r30 r31 (by decide +kernel)
  have r33 := s (-6,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r34 := e (-6,-1,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r28 r33 r13 r3 (by decide +kernel)
  have r35 := e (-6,0,1) (-18,-3,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r32 r34 r23 r19 (by decide +kernel)
  have r36 := s (-5,-3,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r37 := e (-5,-2,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r33 r36 r2 r3 (by decide +kernel)
  have r38 := e (-5,-1,1) (-14,-4,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r34 r37 r23 r33 (by decide +kernel)
  have r39 := s (10,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r40 := s (11,2,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r41 := e (11,3,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r39 r40 r2 r3 (by decide +kernel)
  have r42 := s (12,2,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r43 := e (12,3,-1) (11,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r41 r42 r40 r3 (by decide +kernel)
  have r44 := s (13,2,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r45 := e (13,3,-1) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r43 r44 r8 r3 (by decide +kernel)
  have r46 := s (5,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r47 := s (6,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r48 := e (6,4,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := s (7,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r50 := e (7,4,-1) (6,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r48 r49 r47 r3 (by decide +kernel)
  have r51 := s (8,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r52 := e (8,4,-1) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r50 r51 r8 r3 (by decide +kernel)
  have r53 := s (9,3,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r54 := e (9,4,-1) (7,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r52 r53 r49 r3 (by decide +kernel)
  have r55 := e (-5,0,1) (9,5,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r35 r38 r45 r54 (by decide +kernel)
  have r56 := s (-4,-3,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r57 := e (-4,-2,1) (-5,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r37 r56 r36 r3 (by decide +kernel)
  have r58 := e (-4,-1,1) (11,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r38 r57 r39 r21 (by decide +kernel)
  have r59 := s (-13,-5,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r60 := s (-17,-4,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r61 := s (-16,-5,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r62 := e (-16,-4,2) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r60 r61 r2 r3 (by decide +kernel)
  have r63 := s (-15,-5,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r64 := e (-15,-4,2) (-16,-4,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r62 r63 r61 r3 (by decide +kernel)
  have r65 := e (-4,0,1) (-29,-9,4) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r55 r58 r59 r64 (by decide +kernel)
  have r66 := s (-3,-3,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r67 := e (-3,-2,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r57 r66 r8 r3 (by decide +kernel)
  have r68 := s (-14,-5,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r69 := e (-3,-1,1) (-13,-4,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r58 r67 r68 r37 (by decide +kernel)
  have r70 := s (21,9,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r71 := s (22,8,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r72 := e (22,9,-3) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r70 r71 r2 r3 (by decide +kernel)
  have r73 := s (23,8,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r74 := e (23,9,-3) (22,9,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r72 r73 r71 r3 (by decide +kernel)
  have r75 := s (24,8,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r76 := e (24,9,-3) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r74 r75 r8 r3 (by decide +kernel)
  have r77 := s (25,8,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r78 := e (25,9,-3) (23,9,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r76 r77 r73 r3 (by decide +kernel)
  have r79 := s (26,8,-3) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r80 := e (26,9,-3) (3,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r78 r79 r13 r3 (by decide +kernel)
  have r81 := e (10,4,-1) (3,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r54 r39 r13 r3 (by decide +kernel)
  have r82 := e (-3,0,1) (6,2,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r65 r69 r80 r81 (by decide +kernel)
  have r83 := s (-2,-3,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r84 := e (-2,-2,1) (-4,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r67 r83 r56 r3 (by decide +kernel)
  have r85 := e (-2,-1,1) (2,2,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r69 r84 r41 r31 (by decide +kernel)
  have r86 := e (-2,0,1) (-13,-4,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r82 r85 r23 r57 (by decide +kernel)
  have r87 := s (-1,-3,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r88 := e (-1,-2,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r84 r87 r13 r3 (by decide +kernel)
  have r89 := e (-1,-1,1) (-8,-5,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r85 r88 r66 r57 (by decide +kernel)
  have r90 := e (11,4,-1) (18,6,-2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r81 r41 r51 r39 (by decide +kernel)
  have r91 := e (12,4,-1) (-5,-1,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r90 r43 r33 r21 (by decide +kernel)
  have r92 := s (0,5,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r93 := s (1,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r94 := e (1,5,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r92 r93 r2 r3 (by decide +kernel)
  have r95 := s (2,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r96 := e (2,5,-1) (1,5,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r94 r95 r93 r3 (by decide +kernel)
  have r97 := s (3,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r98 := e (3,5,-1) (2,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r96 r97 r8 r3 (by decide +kernel)
  have r99 := s (4,4,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
  have r100 := e (4,5,-1) (2,5,-1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r98 r99 r95 r3 (by decide +kernel)
  have r101 := e (5,5,-1) (3,1,0) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r100 r46 r13 r3 (by decide +kernel)
  have r102 := e (6,5,-1) (8,8,-2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r101 r48 r97 r46 (by decide +kernel)
  have r103 := e (7,5,-1) (0,-2,1) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r102 r50 r87 r21 (by decide +kernel)
  have r104 := e (-1,0,1) (-5,-3,2) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega) r86 r89 r91 r103 (by decide +kernel)
  exact stop (0,0,1) r104 (by decide +kernel) (by clear * - h0 h1 h2 h3 h4; dsimp only; omega)
set_option maxHeartbeats 12800000 in
private theorem lowerSeam (K N T : ℤ) (h1 : 14*K < 3*N) (h2 : 4*N < 19*K) (h3 : T = 4*N+3*K)
    (F : ℤ → ℤ) (init : ∀ i : ℤ, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K))+F (i-F (i-N))) : False := by
  obtain ⟨s,e,stop⟩ := machine K N T F init step
  have r0 := s (-18,0,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r1 := s (-17,-1,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r3 := s (0,1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r4 := e (-17,0,1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-16,-1,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r6 := e (-16,0,1) (-17,0,1) (by clear * - h1 h2 h3; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-15,-1,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r9 := e (-15,0,1) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-14,-1,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r11 := e (-14,0,1) (-16,0,1) (by clear * - h1 h2 h3; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-13,-1,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r13 := s (3,0,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r14 := e (-13,0,1) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r11 r12 r13 r3 (by decide +kernel)
  have r15 := s (-12,-2,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r16 := e (-12,-1,1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r12 r15 r2 r3 (by decide +kernel)
  have r17 := e (-12,0,1) (-28,-2,2) (by clear * - h1 h2 h3; dsimp only; omega) r14 r16 r7 r12 (by decide +kernel)
  have r18 := s (-11,-2,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r19 := e (-11,-1,1) (-12,-1,1) (by clear * - h1 h2 h3; dsimp only; omega) r16 r18 r15 r3 (by decide +kernel)
  have r20 := s (17,2,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r21 := e (1,1,0) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r22 := e (-11,0,1) (18,3,-1) (by clear * - h1 h2 h3; dsimp only; omega) r17 r19 r20 r21 (by decide +kernel)
  have r23 := s (-10,-2,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r24 := e (-10,-1,1) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r19 r23 r8 r3 (by decide +kernel)
  have r25 := s (-28,-3,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r26 := e (-10,0,1) (-27,-2,2) (by clear * - h1 h2 h3; dsimp only; omega) r22 r24 r25 r16 (by decide +kernel)
  have r27 := s (-9,-2,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r28 := e (-9,-1,1) (-11,-1,1) (by clear * - h1 h2 h3; dsimp only; omega) r24 r27 r18 r3 (by decide +kernel)
  have r29 := s (18,1,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r30 := e (18,2,-1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r20 r29 r2 r3 (by decide +kernel)
  have r31 := e (2,1,0) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r21 r8 r2 r3 (by decide +kernel)
  have r32 := e (-9,0,1) (2,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r26 r28 r30 r31 (by decide +kernel)
  have r33 := s (-8,-2,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r34 := e (-8,-1,1) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r28 r33 r13 r3 (by decide +kernel)
  have r35 := e (-8,0,1) (-22,-3,2) (by clear * - h1 h2 h3; dsimp only; omega) r32 r34 r23 r19 (by decide +kernel)
  have r36 := s (-7,-3,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r37 := e (-7,-2,1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r33 r36 r2 r3 (by decide +kernel)
  have r38 := e (-7,-1,1) (-18,-4,2) (by clear * - h1 h2 h3; dsimp only; omega) r34 r37 r23 r33 (by decide +kernel)
  have r39 := s (12,3,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r40 := s (13,2,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r41 := e (13,3,-1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r39 r40 r2 r3 (by decide +kernel)
  have r42 := s (14,2,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r43 := e (14,3,-1) (13,3,-1) (by clear * - h1 h2 h3; dsimp only; omega) r41 r42 r40 r3 (by decide +kernel)
  have r44 := s (15,2,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r45 := e (15,3,-1) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r43 r44 r8 r3 (by decide +kernel)
  have r46 := s (7,4,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r47 := s (8,3,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r48 := e (8,4,-1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r46 r47 r2 r3 (by decide +kernel)
  have r49 := s (9,3,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r50 := e (9,4,-1) (8,4,-1) (by clear * - h1 h2 h3; dsimp only; omega) r48 r49 r47 r3 (by decide +kernel)
  have r51 := s (10,3,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r52 := e (10,4,-1) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r50 r51 r8 r3 (by decide +kernel)
  have r53 := s (11,3,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r54 := e (11,4,-1) (9,4,-1) (by clear * - h1 h2 h3; dsimp only; omega) r52 r53 r49 r3 (by decide +kernel)
  have r55 := e (-7,0,1) (11,5,-1) (by clear * - h1 h2 h3; dsimp only; omega) r35 r38 r45 r54 (by decide +kernel)
  have r56 := s (-6,-3,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r57 := e (-6,-2,1) (-7,-2,1) (by clear * - h1 h2 h3; dsimp only; omega) r37 r56 r36 r3 (by decide +kernel)
  have r58 := e (-6,-1,1) (13,4,-1) (by clear * - h1 h2 h3; dsimp only; omega) r38 r57 r39 r21 (by decide +kernel)
  have r59 := s (-17,-5,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r60 := s (-21,-4,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r61 := s (-20,-5,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r62 := e (-20,-4,2) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r60 r61 r2 r3 (by decide +kernel)
  have r63 := s (-19,-5,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r64 := e (-19,-4,2) (-20,-4,2) (by clear * - h1 h2 h3; dsimp only; omega) r62 r63 r61 r3 (by decide +kernel)
  have r65 := e (-6,0,1) (-37,-9,4) (by clear * - h1 h2 h3; dsimp only; omega) r55 r58 r59 r64 (by decide +kernel)
  have r66 := s (-5,-3,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r67 := e (-5,-2,1) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r57 r66 r8 r3 (by decide +kernel)
  have r68 := s (-18,-5,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r69 := e (-5,-1,1) (-17,-4,2) (by clear * - h1 h2 h3; dsimp only; omega) r58 r67 r68 r37 (by decide +kernel)
  have r70 := s (27,9,-3) (by clear * - h1 h2 h3; dsimp only; omega)
  have r71 := s (28,8,-3) (by clear * - h1 h2 h3; dsimp only; omega)
  have r72 := e (28,9,-3) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r70 r71 r2 r3 (by decide +kernel)
  have r73 := s (29,8,-3) (by clear * - h1 h2 h3; dsimp only; omega)
  have r74 := e (29,9,-3) (28,9,-3) (by clear * - h1 h2 h3; dsimp only; omega) r72 r73 r71 r3 (by decide +kernel)
  have r75 := s (30,8,-3) (by clear * - h1 h2 h3; dsimp only; omega)
  have r76 := e (30,9,-3) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r74 r75 r8 r3 (by decide +kernel)
  have r77 := s (31,8,-3) (by clear * - h1 h2 h3; dsimp only; omega)
  have r78 := e (31,9,-3) (29,9,-3) (by clear * - h1 h2 h3; dsimp only; omega) r76 r77 r73 r3 (by decide +kernel)
  have r79 := s (32,8,-3) (by clear * - h1 h2 h3; dsimp only; omega)
  have r80 := e (32,9,-3) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r78 r79 r13 r3 (by decide +kernel)
  have r81 := e (12,4,-1) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r54 r39 r13 r3 (by decide +kernel)
  have r82 := e (-5,0,1) (6,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r65 r69 r80 r81 (by decide +kernel)
  have r83 := s (-4,-3,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r84 := e (-4,-2,1) (-6,-2,1) (by clear * - h1 h2 h3; dsimp only; omega) r67 r83 r56 r3 (by decide +kernel)
  have r85 := e (-4,-1,1) (2,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r69 r84 r41 r31 (by decide +kernel)
  have r86 := e (-4,0,1) (-17,-4,2) (by clear * - h1 h2 h3; dsimp only; omega) r82 r85 r23 r57 (by decide +kernel)
  have r87 := s (-3,-3,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r88 := e (-3,-2,1) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r84 r87 r13 r3 (by decide +kernel)
  have r89 := e (-3,-1,1) (-12,-5,2) (by clear * - h1 h2 h3; dsimp only; omega) r85 r88 r66 r57 (by decide +kernel)
  have r90 := e (13,4,-1) (22,6,-2) (by clear * - h1 h2 h3; dsimp only; omega) r81 r41 r51 r39 (by decide +kernel)
  have r91 := e (14,4,-1) (-7,-1,1) (by clear * - h1 h2 h3; dsimp only; omega) r90 r43 r33 r21 (by decide +kernel)
  have r92 := s (3,5,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r93 := s (4,4,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r94 := e (4,5,-1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r92 r93 r2 r3 (by decide +kernel)
  have r95 := s (5,4,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r96 := e (5,5,-1) (4,5,-1) (by clear * - h1 h2 h3; dsimp only; omega) r94 r95 r93 r3 (by decide +kernel)
  have r97 := s (6,4,-1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r98 := e (6,5,-1) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r96 r97 r8 r3 (by decide +kernel)
  have r99 := e (7,5,-1) (5,5,-1) (by clear * - h1 h2 h3; dsimp only; omega) r98 r46 r95 r3 (by decide +kernel)
  have r100 := e (8,5,-1) (10,4,-1) (by clear * - h1 h2 h3; dsimp only; omega) r99 r48 r13 r46 (by decide +kernel)
  have r101 := s (-1,1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r102 := e (9,5,-1) (0,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r100 r50 r101 r21 (by decide +kernel)
  have r103 := e (-3,0,1) (-7,1,1) (by clear * - h1 h2 h3; dsimp only; omega) r86 r89 r91 r102 (by decide +kernel)
  have r104 := s (-2,-4,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r105 := e (-2,-3,1) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r87 r104 r2 r3 (by decide +kernel)
  have r106 := e (-2,-2,1) (-8,-6,2) (by clear * - h1 h2 h3; dsimp only; omega) r88 r105 r66 r87 (by decide +kernel)
  have r107 := e (-2,-1,1) (4,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r89 r106 r52 r98 (by decide +kernel)
  have r108 := s (5,-1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r109 := e (-2,0,1) (-2,-3,1) (by clear * - h1 h2 h3; dsimp only; omega) r103 r107 r108 r57 (by decide +kernel)
  have r110 := s (-1,-4,1) (by clear * - h1 h2 h3; dsimp only; omega)
  have r111 := e (-1,-3,1) (-2,-3,1) (by clear * - h1 h2 h3; dsimp only; omega) r105 r110 r104 r3 (by decide +kernel)
  have r112 := e (-1,-2,1) (8,5,-1) (by clear * - h1 h2 h3; dsimp only; omega) r106 r111 r46 r21 (by decide +kernel)
  have r113 := s (-11,-6,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r114 := s (-10,-7,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r115 := e (-10,-6,2) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r113 r114 r2 r3 (by decide +kernel)
  have r116 := s (-9,-7,2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r117 := e (-9,-6,2) (-10,-6,2) (by clear * - h1 h2 h3; dsimp only; omega) r115 r116 r114 r3 (by decide +kernel)
  have r118 := e (-1,-1,1) (-15,-9,3) (by clear * - h1 h2 h3; dsimp only; omega) r107 r112 r66 r117 (by decide +kernel)
  have r119 := s (-10,3,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r120 := s (-9,2,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r121 := e (-9,3,0) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r119 r120 r2 r3 (by decide +kernel)
  have r122 := s (-8,2,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r123 := e (-8,3,0) (-9,3,0) (by clear * - h1 h2 h3; dsimp only; omega) r121 r122 r120 r3 (by decide +kernel)
  have r124 := s (-7,2,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r125 := e (-7,3,0) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r123 r124 r8 r3 (by decide +kernel)
  have r126 := s (-6,2,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r127 := e (-6,3,0) (-8,3,0) (by clear * - h1 h2 h3; dsimp only; omega) r125 r126 r122 r3 (by decide +kernel)
  have r128 := s (-5,2,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r129 := e (-5,3,0) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r127 r128 r13 r3 (by decide +kernel)
  have r130 := s (-4,1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r131 := e (-4,2,0) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r128 r130 r2 r3 (by decide +kernel)
  have r132 := e (-4,3,0) (-12,4,0) (by clear * - h1 h2 h3; dsimp only; omega) r129 r131 r124 r128 (by decide +kernel)
  have r133 := s (-3,1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r134 := e (-3,2,0) (-4,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r131 r133 r130 r3 (by decide +kernel)
  have r135 := s (9,-1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r136 := e (-3,3,0) (10,0,0) (by clear * - h1 h2 h3; dsimp only; omega) r132 r134 r135 r21 (by decide +kernel)
  have r137 := s (-2,1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r138 := e (-2,2,0) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r134 r137 r8 r3 (by decide +kernel)
  have r139 := s (-12,3,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r140 := e (-2,3,0) (-11,4,0) (by clear * - h1 h2 h3; dsimp only; omega) r136 r138 r139 r131 (by decide +kernel)
  have r141 := e (-1,2,0) (-3,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r138 r101 r133 r3 (by decide +kernel)
  have r142 := s (10,-2,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r143 := e (10,-1,0) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r135 r142 r2 r3 (by decide +kernel)
  have r144 := e (-1,3,0) (2,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r140 r141 r143 r31 (by decide +kernel)
  have r145 := e (0,2,0) (3,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r141 r3 r13 r3 (by decide +kernel)
  have r146 := e (0,3,0) (-6,3,0) (by clear * - h1 h2 h3; dsimp only; omega) r144 r145 r137 r134 (by decide +kernel)
  have r147 := e (1,2,0) (-2,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r145 r21 r137 r3 (by decide +kernel)
  have r148 := s (4,0,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r149 := e (5,0,0) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r148 r108 r2 r3 (by decide +kernel)
  have r150 := s (6,-1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r151 := e (6,0,0) (5,0,0) (by clear * - h1 h2 h3; dsimp only; omega) r149 r150 r108 r3 (by decide +kernel)
  have r152 := s (7,-1,0) (by clear * - h1 h2 h3; dsimp only; omega)
  have r153 := e (7,0,0) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r151 r152 r8 r3 (by decide +kernel)
  have r154 := e (3,1,0) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r31 r13 r8 r3 (by decide +kernel)
  have r155 := e (1,3,0) (4,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r146 r147 r153 r154 (by decide +kernel)
  have r156 := s (6,9,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r157 := s (7,8,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r158 := e (7,9,-2) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r156 r157 r2 r3 (by decide +kernel)
  have r159 := s (8,8,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r160 := e (8,9,-2) (7,9,-2) (by clear * - h1 h2 h3; dsimp only; omega) r158 r159 r157 r3 (by decide +kernel)
  have r161 := s (9,8,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r162 := e (9,9,-2) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r160 r161 r8 r3 (by decide +kernel)
  have r163 := s (10,8,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r164 := e (10,9,-2) (8,9,-2) (by clear * - h1 h2 h3; dsimp only; omega) r162 r163 r159 r3 (by decide +kernel)
  have r165 := s (11,7,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r166 := e (11,8,-2) (1,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r163 r165 r2 r3 (by decide +kernel)
  have r167 := e (11,9,-2) (13,8,-2) (by clear * - h1 h2 h3; dsimp only; omega) r164 r166 r13 r163 (by decide +kernel)
  have r168 := s (12,7,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r169 := e (12,8,-2) (11,8,-2) (by clear * - h1 h2 h3; dsimp only; omega) r166 r168 r165 r3 (by decide +kernel)
  have r170 := e (12,9,-2) (0,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r167 r169 r101 r21 (by decide +kernel)
  have r171 := s (13,7,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r172 := e (13,8,-2) (2,1,0) (by clear * - h1 h2 h3; dsimp only; omega) r169 r171 r8 r3 (by decide +kernel)
  have r173 := e (13,9,-2) (14,8,-2) (by clear * - h1 h2 h3; dsimp only; omega) r170 r172 r171 r166 (by decide +kernel)
  have r174 := s (14,7,-2) (by clear * - h1 h2 h3; dsimp only; omega)
  have r175 := e (14,8,-2) (12,8,-2) (by clear * - h1 h2 h3; dsimp only; omega) r172 r174 r168 r3 (by decide +kernel)
  have r176 := e (14,9,-2) (1,2,0) (by clear * - h1 h2 h3; dsimp only; omega) r173 r175 r3 r31 (by decide +kernel)
  have r177 := e (-1,0,1) (5,4,0) (by clear * - h1 h2 h3; dsimp only; omega) r109 r118 r155 r176 (by decide +kernel)
  exact stop (0,0,1) r177 (by decide +kernel) (by clear * - h1 h2 h3; dsimp only; omega)
set_option maxHeartbeats 12800000 in
private theorem upperSeam (K N T : ℤ) (h0 : 0 < K) (h1 : 22*K+N < T) (h2 : 3*T < 40*K+8*N) (h3 : 8*T < 55*K+31*N) (h4 : 31*K+20*N < 5*T) (h5 : 85*K+46*N ≤ 12*T)
    (F : ℤ → ℤ) (init : ∀ i : ℤ, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K))+F (i-F (i-N))) : False := by
  obtain ⟨s,e,stop⟩ := machine K N T F init step
  have r0 := s (-23,0,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r1 := s (-22,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r2 := s (1,0,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r3 := s (0,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r4 := e (-22,0,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r0 r1 r2 r3 (by decide +kernel)
  have r5 := s (-21,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r6 := e (-21,0,1) (-22,0,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r4 r5 r1 r3 (by decide +kernel)
  have r7 := s (-20,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r8 := s (2,0,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r9 := e (-20,0,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r6 r7 r8 r3 (by decide +kernel)
  have r10 := s (-19,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r11 := e (-19,0,1) (-21,0,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r9 r10 r5 r3 (by decide +kernel)
  have r12 := s (-18,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r13 := s (3,0,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r14 := e (-18,0,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r11 r12 r13 r3 (by decide +kernel)
  have r15 := s (-17,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r16 := e (-17,0,1) (-20,0,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r14 r15 r7 r3 (by decide +kernel)
  have r17 := s (-16,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r18 := e (-16,-1,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r15 r17 r2 r3 (by decide +kernel)
  have r19 := s (4,0,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r20 := e (-16,0,1) (-13,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r16 r18 r19 r15 (by decide +kernel)
  have r21 := s (-15,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r22 := e (-15,-1,1) (-16,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r18 r21 r17 r3 (by decide +kernel)
  have r23 := s (-2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r24 := e (1,1,0) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r3 r2 r2 r3 (by decide +kernel)
  have r25 := e (-15,0,1) (-1,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r20 r22 r23 r24 (by decide +kernel)
  have r26 := s (-14,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r27 := e (-14,-1,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r22 r26 r8 r3 (by decide +kernel)
  have r28 := s (-13,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r29 := e (-14,0,1) (-12,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r25 r27 r28 r18 (by decide +kernel)
  have r30 := e (-13,-1,1) (-15,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r27 r28 r21 r3 (by decide +kernel)
  have r31 := s (-1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r32 := e (2,1,0) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r24 r8 r2 r3 (by decide +kernel)
  have r33 := e (-13,0,1) (0,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r29 r30 r31 r32 (by decide +kernel)
  have r34 := s (-12,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r35 := e (-12,-1,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r30 r34 r13 r3 (by decide +kernel)
  have r36 := e (-12,0,1) (-28,-3,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r33 r35 r34 r22 (by decide +kernel)
  have r37 := s (-11,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r38 := e (-11,-2,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r34 r37 r2 r3 (by decide +kernel)
  have r39 := e (-11,-1,1) (-26,-4,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r35 r38 r26 r34 (by decide +kernel)
  have r40 := s (16,3,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r41 := s (17,2,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r42 := e (17,3,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r40 r41 r2 r3 (by decide +kernel)
  have r43 := s (11,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r44 := s (12,3,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r45 := e (12,4,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r43 r44 r2 r3 (by decide +kernel)
  have r46 := s (13,3,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r47 := e (13,4,-1) (12,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r45 r46 r44 r3 (by decide +kernel)
  have r48 := s (14,3,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r49 := e (14,4,-1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r47 r48 r8 r3 (by decide +kernel)
  have r50 := s (15,3,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r51 := e (15,4,-1) (13,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r49 r50 r46 r3 (by decide +kernel)
  have r52 := e (-11,0,1) (14,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r36 r39 r42 r51 (by decide +kernel)
  have r53 := s (-10,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r54 := e (-10,-2,1) (-11,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r38 r53 r37 r3 (by decide +kernel)
  have r55 := e (-10,-1,1) (17,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r39 r54 r40 r24 (by decide +kernel)
  have r56 := s (-24,-5,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r57 := s (-29,-4,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r58 := s (-28,-5,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r59 := e (-28,-4,2) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r57 r58 r2 r3 (by decide +kernel)
  have r60 := s (-27,-5,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r61 := e (-27,-4,2) (-28,-4,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r59 r60 r58 r3 (by decide +kernel)
  have r62 := e (-10,0,1) (-52,-9,4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r52 r55 r56 r61 (by decide +kernel)
  have r63 := s (-9,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r64 := e (-9,-2,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r54 r63 r8 r3 (by decide +kernel)
  have r65 := s (-26,-5,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r66 := e (-9,-1,1) (-25,-4,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r55 r64 r65 r38 (by decide +kernel)
  have r67 := s (39,9,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r68 := s (40,8,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r69 := e (40,9,-3) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r67 r68 r2 r3 (by decide +kernel)
  have r70 := s (41,8,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r71 := e (41,9,-3) (40,9,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r69 r70 r68 r3 (by decide +kernel)
  have r72 := s (42,8,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r73 := e (42,9,-3) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r71 r72 r8 r3 (by decide +kernel)
  have r74 := s (43,8,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r75 := e (43,9,-3) (41,9,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r73 r74 r70 r3 (by decide +kernel)
  have r76 := e (16,4,-1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r51 r40 r13 r3 (by decide +kernel)
  have r77 := e (-9,0,1) (44,10,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r62 r66 r75 r76 (by decide +kernel)
  have r78 := s (-8,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r79 := e (-8,-2,1) (-10,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r64 r78 r53 r3 (by decide +kernel)
  have r80 := e (-8,-1,1) (2,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r66 r79 r42 r32 (by decide +kernel)
  have r81 := s (-52,-10,4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r82 := e (-8,0,1) (-63,-12,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r77 r80 r81 r54 (by decide +kernel)
  have r83 := s (-7,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r84 := e (-7,-2,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r79 r83 r13 r3 (by decide +kernel)
  have r85 := e (-7,-1,1) (-20,-5,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r80 r84 r63 r54 (by decide +kernel)
  have r86 := s (51,12,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r87 := s (52,11,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r88 := e (52,12,-4) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r86 r87 r2 r3 (by decide +kernel)
  have r89 := s (53,11,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r90 := e (53,12,-4) (52,12,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r88 r89 r87 r3 (by decide +kernel)
  have r91 := s (54,11,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r92 := e (54,12,-4) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r90 r91 r8 r3 (by decide +kernel)
  have r93 := s (55,11,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r94 := e (55,12,-4) (53,12,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r92 r93 r89 r3 (by decide +kernel)
  have r95 := s (56,11,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r96 := e (56,12,-4) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r94 r95 r13 r3 (by decide +kernel)
  have r97 := s (6,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r98 := s (7,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r99 := e (7,5,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r97 r98 r2 r3 (by decide +kernel)
  have r100 := s (8,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r101 := e (8,5,-1) (7,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r99 r100 r98 r3 (by decide +kernel)
  have r102 := s (9,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r103 := e (9,5,-1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r101 r102 r8 r3 (by decide +kernel)
  have r104 := s (10,4,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r105 := e (10,5,-1) (8,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r103 r104 r100 r3 (by decide +kernel)
  have r106 := e (11,5,-1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r105 r43 r13 r3 (by decide +kernel)
  have r107 := e (12,5,-1) (20,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r106 r45 r102 r43 (by decide +kernel)
  have r108 := e (13,5,-1) (-6,-2,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r107 r47 r83 r24 (by decide +kernel)
  have r109 := e (-7,0,1) (-3,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r82 r85 r96 r108 (by decide +kernel)
  have r110 := s (-6,-4,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r111 := e (-6,-3,1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r83 r110 r2 r3 (by decide +kernel)
  have r112 := e (-6,-2,1) (-16,-6,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r84 r111 r63 r83 (by decide +kernel)
  have r113 := e (-6,-1,1) (10,6,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r85 r112 r49 r105 (by decide +kernel)
  have r114 := s (-3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r115 := s (-18,-6,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r116 := s (-17,-7,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r117 := e (-17,-6,2) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r115 r116 r2 r3 (by decide +kernel)
  have r118 := s (-16,-7,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r119 := e (-16,-6,2) (-17,-6,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r117 r118 r116 r3 (by decide +kernel)
  have r120 := e (-6,0,1) (-20,-5,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r109 r113 r114 r119 (by decide +kernel)
  have r121 := s (-5,-4,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r122 := e (-5,-3,1) (-6,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r111 r121 r110 r3 (by decide +kernel)
  have r123 := e (-5,-2,1) (12,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r112 r122 r43 r24 (by decide +kernel)
  have r124 := s (-15,-7,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r125 := e (-5,-1,1) (-14,-6,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r113 r123 r124 r117 (by decide +kernel)
  have r126 := s (20,7,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r127 := e (14,5,-1) (21,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r108 r49 r126 r45 (by decide +kernel)
  have r128 := e (15,5,-1) (2,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r127 r51 r111 r32 (by decide +kernel)
  have r129 := s (0,6,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r130 := s (1,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r131 := e (1,6,-1) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r129 r130 r2 r3 (by decide +kernel)
  have r132 := s (2,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r133 := e (2,6,-1) (1,6,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r131 r132 r130 r3 (by decide +kernel)
  have r134 := s (3,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r135 := e (3,6,-1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r133 r134 r8 r3 (by decide +kernel)
  have r136 := s (4,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r137 := e (4,6,-1) (2,6,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r135 r136 r132 r3 (by decide +kernel)
  have r138 := s (5,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r139 := e (5,6,-1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r137 r138 r13 r3 (by decide +kernel)
  have r140 := e (6,6,-1) (3,6,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r139 r97 r134 r3 (by decide +kernel)
  have r141 := e (7,6,-1) (10,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r140 r99 r19 r97 (by decide +kernel)
  have r142 := e (8,6,-1) (-1,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r141 r101 r23 r24 (by decide +kernel)
  have r143 := e (9,6,-1) (11,5,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r142 r103 r104 r99 (by decide +kernel)
  have r144 := e (-5,0,1) (13,7,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r120 r125 r128 r143 (by decide +kernel)
  have r145 := s (-4,-4,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r146 := e (-4,-3,1) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r122 r145 r8 r3 (by decide +kernel)
  have r147 := e (-4,-2,1) (-15,-6,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r123 r146 r118 r111 (by decide +kernel)
  have r148 := e (-4,-1,1) (11,6,-1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r125 r147 r105 r106 (by decide +kernel)
  have r149 := e (-15,-6,2) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r119 r124 r8 r3 (by decide +kernel)
  have r150 := e (-4,0,1) (-15,-6,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r144 r148 r116 r149 (by decide +kernel)
  have r151 := s (-3,-4,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r152 := e (-3,-3,1) (-5,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r146 r151 r121 r3 (by decide +kernel)
  have r153 := e (-3,-2,1) (2,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r147 r152 r45 r32 (by decide +kernel)
  have r154 := s (-14,-7,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r155 := e (-3,-1,1) (-20,-10,3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r148 r153 r154 r122 (by decide +kernel)
  have r156 := e (10,6,-1) (0,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r143 r105 r31 r32 (by decide +kernel)
  have r157 := e (11,6,-1) (18,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r156 r106 r43 r101 (by decide +kernel)
  have r158 := e (12,6,-1) (-9,-1,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r157 r107 r111 r79 (by decide +kernel)
  have r159 := s (7,10,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r160 := s (8,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r161 := e (8,10,-2) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r159 r160 r2 r3 (by decide +kernel)
  have r162 := s (9,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r163 := e (9,10,-2) (8,10,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r161 r162 r160 r3 (by decide +kernel)
  have r164 := s (10,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r165 := e (10,10,-2) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r163 r164 r8 r3 (by decide +kernel)
  have r166 := s (11,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r167 := e (11,10,-2) (9,10,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r165 r166 r162 r3 (by decide +kernel)
  have r168 := s (12,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r169 := e (12,10,-2) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r167 r168 r13 r3 (by decide +kernel)
  have r170 := s (13,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r171 := e (13,9,-2) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r168 r170 r2 r3 (by decide +kernel)
  have r172 := e (13,10,-2) (22,18,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r169 r171 r164 r168 (by decide +kernel)
  have r173 := s (14,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r174 := e (14,9,-2) (13,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r171 r173 r170 r3 (by decide +kernel)
  have r175 := s (-8,-8,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r176 := e (14,10,-2) (-7,-7,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r172 r174 r175 r24 (by decide +kernel)
  have r177 := s (15,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r178 := e (15,9,-2) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r174 r177 r8 r3 (by decide +kernel)
  have r179 := s (22,17,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r180 := e (15,10,-2) (23,18,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r176 r178 r179 r171 (by decide +kernel)
  have r181 := s (16,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r182 := e (16,9,-2) (14,9,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r178 r181 r173 r3 (by decide +kernel)
  have r183 := s (-7,-9,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r184 := e (-7,-8,2) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r175 r183 r2 r3 (by decide +kernel)
  have r185 := e (16,10,-2) (2,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r180 r182 r184 r32 (by decide +kernel)
  have r186 := s (17,8,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r187 := e (17,9,-2) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r182 r186 r13 r3 (by decide +kernel)
  have r188 := e (17,10,-2) (28,17,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r185 r187 r177 r174 (by decide +kernel)
  have r189 := e (-3,0,1) (19,16,-3) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r150 r155 r158 r188 (by decide +kernel)
  have r190 := s (-2,-4,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r191 := e (-2,-3,1) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r152 r190 r13 r3 (by decide +kernel)
  have r192 := e (-2,-2,1) (-10,-7,2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r153 r191 r145 r122 (by decide +kernel)
  have r193 := s (18,7,-2) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r194 := e (18,8,-2) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r186 r193 r2 r3 (by decide +kernel)
  have r195 := e (18,9,-2) (32,16,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r187 r194 r177 r186 (by decide +kernel)
  have r196 := e (-2,-1,1) (31,18,-4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r155 r192 r195 r142 (by decide +kernel)
  have r197 := s (-21,-16,4) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r198 := s (-37,-18,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r199 := s (-36,-19,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r200 := e (-36,-18,5) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r198 r199 r2 r3 (by decide +kernel)
  have r201 := s (-35,-19,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r202 := e (-35,-18,5) (-36,-18,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r200 r201 r199 r3 (by decide +kernel)
  have r203 := s (-34,-19,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r204 := e (-34,-18,5) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r202 r203 r8 r3 (by decide +kernel)
  have r205 := s (-33,-19,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r206 := e (-33,-18,5) (-35,-18,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r204 r205 r201 r3 (by decide +kernel)
  have r207 := e (-2,0,1) (-56,-34,9) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r189 r196 r197 r206 (by decide +kernel)
  have r208 := s (-1,-4,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r209 := e (-1,-3,1) (-4,-3,1) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r191 r208 r145 r3 (by decide +kernel)
  have r210 := e (3,1,0) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r32 r13 r8 r3 (by decide +kernel)
  have r211 := e (-1,-2,1) (4,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r192 r209 r103 r210 (by decide +kernel)
  have r212 := s (-32,-19,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r213 := e (-1,-1,1) (-38,-22,6) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r196 r211 r212 r122 (by decide +kernel)
  have r214 := s (44,34,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r215 := s (45,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r216 := e (45,34,-8) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r214 r215 r2 r3 (by decide +kernel)
  have r217 := s (46,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r218 := e (46,34,-8) (45,34,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r216 r217 r215 r3 (by decide +kernel)
  have r219 := s (47,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r220 := e (47,34,-8) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r218 r219 r8 r3 (by decide +kernel)
  have r221 := s (48,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r222 := e (48,34,-8) (46,34,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r220 r221 r217 r3 (by decide +kernel)
  have r223 := s (49,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r224 := e (49,34,-8) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r222 r223 r13 r3 (by decide +kernel)
  have r225 := s (50,32,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r226 := e (50,33,-8) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r223 r225 r2 r3 (by decide +kernel)
  have r227 := e (50,34,-8) (96,66,-16) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r224 r226 r219 r223 (by decide +kernel)
  have r228 := s (51,32,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r229 := e (51,33,-8) (50,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r226 r228 r225 r3 (by decide +kernel)
  have r230 := s (-45,-32,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r231 := e (51,34,-8) (-44,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r227 r229 r230 r24 (by decide +kernel)
  have r232 := s (52,32,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r233 := e (52,33,-8) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r229 r232 r8 r3 (by decide +kernel)
  have r234 := s (96,65,-16) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r235 := e (52,34,-8) (97,66,-16) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r231 r233 r234 r226 (by decide +kernel)
  have r236 := s (53,32,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r237 := e (53,33,-8) (51,33,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r233 r236 r228 r3 (by decide +kernel)
  have r238 := s (-44,-33,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r239 := e (-44,-32,8) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r230 r238 r2 r3 (by decide +kernel)
  have r240 := e (53,34,-8) (2,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r235 r237 r239 r32 (by decide +kernel)
  have r241 := s (54,32,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r242 := e (54,33,-8) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r237 r241 r13 r3 (by decide +kernel)
  have r243 := e (54,34,-8) (102,65,-16) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r240 r242 r232 r229 (by decide +kernel)
  have r244 := s (55,31,-8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r245 := e (55,32,-8) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r241 r244 r2 r3 (by decide +kernel)
  have r246 := e (55,33,-8) (106,64,-16) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r242 r245 r232 r241 (by decide +kernel)
  have r247 := s (-50,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r248 := s (-49,-32,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r249 := e (-49,-31,8) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r247 r248 r2 r3 (by decide +kernel)
  have r250 := s (-48,-32,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r251 := e (-48,-31,8) (-49,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r249 r250 r248 r3 (by decide +kernel)
  have r252 := s (-47,-32,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r253 := e (-47,-31,8) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r251 r252 r8 r3 (by decide +kernel)
  have r254 := s (-55,-30,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r255 := s (-54,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r256 := e (-54,-30,8) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r254 r255 r2 r3 (by decide +kernel)
  have r257 := s (-53,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r258 := e (-53,-30,8) (-54,-30,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r256 r257 r255 r3 (by decide +kernel)
  have r259 := s (-52,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r260 := e (-52,-30,8) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r258 r259 r8 r3 (by decide +kernel)
  have r261 := s (-51,-31,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r262 := e (-51,-30,8) (-53,-30,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r260 r261 r257 r3 (by decide +kernel)
  have r263 := e (55,34,-8) (-51,-29,8) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r243 r246 r253 r262 (by decide +kernel)
  have r264 := s (25,22,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r265 := s (26,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r266 := e (26,22,-5) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r264 r265 r2 r3 (by decide +kernel)
  have r267 := s (27,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r268 := e (27,22,-5) (26,22,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r266 r267 r265 r3 (by decide +kernel)
  have r269 := s (28,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r270 := e (28,22,-5) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r268 r269 r8 r3 (by decide +kernel)
  have r271 := s (29,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r272 := e (29,22,-5) (27,22,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r270 r271 r267 r3 (by decide +kernel)
  have r273 := s (30,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r274 := e (30,22,-5) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r272 r273 r13 r3 (by decide +kernel)
  have r275 := s (31,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r276 := e (31,22,-5) (28,22,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r274 r275 r269 r3 (by decide +kernel)
  have r277 := s (32,20,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r278 := e (32,21,-5) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r275 r277 r2 r3 (by decide +kernel)
  have r279 := e (32,22,-5) (35,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r276 r278 r19 r275 (by decide +kernel)
  have r280 := s (33,20,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r281 := e (33,21,-5) (32,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r278 r280 r277 r3 (by decide +kernel)
  have r282 := e (33,22,-5) (-1,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r279 r281 r23 r24 (by decide +kernel)
  have r283 := s (34,20,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r284 := e (34,21,-5) (2,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r281 r283 r8 r3 (by decide +kernel)
  have r285 := s (35,20,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r286 := e (34,22,-5) (36,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r282 r284 r285 r278 (by decide +kernel)
  have r287 := e (35,21,-5) (33,21,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r284 r285 r280 r3 (by decide +kernel)
  have r288 := e (35,22,-5) (0,2,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r286 r287 r31 r32 (by decide +kernel)
  have r289 := s (36,20,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r290 := e (36,21,-5) (3,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r287 r289 r13 r3 (by decide +kernel)
  have r291 := e (36,22,-5) (68,41,-10) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r288 r290 r289 r281 (by decide +kernel)
  have r292 := s (37,19,-5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r293 := e (37,20,-5) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r289 r292 r2 r3 (by decide +kernel)
  have r294 := e (37,21,-5) (70,40,-10) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r290 r293 r283 r289 (by decide +kernel)
  have r295 := s (-31,-20,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
  have r296 := e (-31,-19,5) (1,1,0) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r212 r295 r2 r3 (by decide +kernel)
  have r297 := e (37,22,-5) (-34,-17,5) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r291 r294 r296 r206 (by decide +kernel)
  have r298 := e (-1,0,1) (-85,-46,13) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega) r207 r213 r263 r297 (by decide +kernel)
  exact stop (0,0,1) r298 (by decide +kernel) (by clear * - h0 h1 h2 h3 h4 h5; dsimp only; omega)
-- For the finite boundary cases, reuse the credited base-8192 verification with
-- independent parameters n, k and fuel. Zero encodes a failed lookup.
set_option maxHeartbeats 1400000 in
private theorem digitTest (n k fuel : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hu : fuel+k < 8192)
    (test : (let row := fun (a L : ℕ) =>
        let i := a+1
        let get := fun j => L / 8192^(j-1) % 8192
        if i ≤ n then i + 8192*L
        else if L = 0 ∨ i ≤ get k then 0
        else get (get k) + get (get n) + 8192*L
     Nat.beq (Nat.rec (motive := fun _ => ℕ) 1 row (fuel)) 0) = true) :
    ¬ Immortal (n) k := by
  let row := fun (a L : ℕ) =>
        let i := a+1
        let get := fun j => L / 8192^(j-1) % 8192
        if i ≤ n then i + 8192*L
        else if L = 0 ∨ i ≤ get k then 0
        else get (get k) + get (get n) + 8192*L
  let L (a : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 row a
  change Nat.beq (L (fuel)) 0 = true at test
  rintro ⟨f,init,step⟩
  have inv : ∀ a, a ≤ fuel → L a ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ a →
      L a / 8192^(j-1) % 8192 = f (a+1-j) ∧ 0 < f (a+1-j) := by
    intro a
    induction a with
    | zero =>
      intro _
      exact ⟨by change 1 ≠ 0; omega, by omega⟩
    | succ a ih =>
      intro bound
      obtain ⟨live,old⟩ := ih (by omega)
      have recL : L (a+1) = row a (L a) := by rfl
      have push : L (a+1) = f (a+1) + 8192*L a ∧ 0 < f (a+1) ∧ f (a+1) < 8192 := by
        rw [recL]
        by_cases h : a+1 ≤ n
        · have seed := init (a+1) (by omega) h
          rw [seed]
          exact ⟨by simp only [row,if_pos h],Nat.succ_pos _,by omega⟩
        have h' : n < a+1 := by omega
        obtain ⟨p,q,r⟩ := step (a+1) h'
        change f (a+1-n) < a+1 at q
        have high := (step (a+1+k) (by omega)).1
        rw [Nat.add_sub_cancel] at high
        obtain ⟨eqk,kp⟩ := old k hk (by omega)
        obtain ⟨eqn,np⟩ := old n (by omega) (by omega)
        obtain ⟨eq1,p1⟩ := old (f (a+1-k)) kp (by omega)
        obtain ⟨eq2,p2⟩ := old (f (a+1-n)) np (by omega)
        have pass : ¬(L a = 0 ∨ a+1 ≤ f (a+1-k)) := by omega
        simp only [row, if_neg h, eqk, eqn, if_neg pass, eq1, eq2]
        omega
      obtain ⟨eq,pos,lt⟩ := push
      refine ⟨by omega,?_⟩
      intro j hj le
      rw [eq]
      by_cases one : j = 1
      · subst j
        simpa only [Nat.sub_self, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt lt, Nat.add_sub_cancel] using And.intro (Eq.refl (f (a+1))) pos
      have ep : 8192^(j-1) = 8192 * 8192^(j-1-1) := by
        have e : j-1 = (j-1-1)+1 := by omega
        conv => lhs; rw [e,pow_succ']
      rw [ep,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt lt, zero_add]
      rw [show a+1+1-j = a+1-(j-1) by omega]
      exact old (j-1) (by omega) (by omega)
  exact (inv _ le_rfl).1 (Nat.eq_of_beq_eq_true test)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_5_1 : ¬ Immortal 5 1 :=
  digitTest 5 1 57 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_14_3 : ¬ Immortal 14 3 :=
  digitTest 14 3 71 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_16_3 : ¬ Immortal 16 3 :=
  digitTest 16 3 95 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_19_4 : ¬ Immortal 19 4 :=
  digitTest 19 4 141 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_21_4 : ¬ Immortal 21 4 :=
  digitTest 21 4 544 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_24_5 : ¬ Immortal 24 5 :=
  digitTest 24 5 198 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_26_5 : ¬ Immortal 26 5 :=
  digitTest 26 5 157 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_34_7 : ¬ Immortal 34 7 :=
  digitTest 34 7 171 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_37_7 : ¬ Immortal 37 7 :=
  digitTest 37 7 205 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_53_10 : ¬ Immortal 53 10 :=
  digitTest 53 10 317 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_58_11 : ¬ Immortal 58 11 :=
  digitTest 58 11 387 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_69_13 : ¬ Immortal 69 13 :=
  digitTest 69 13 357 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_85_16 : ¬ Immortal 85 16 :=
  digitTest 85 16 508 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_90_17 : ¬ Immortal 90 17 :=
  digitTest 90 17 466 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_101_19 : ¬ Immortal 101 19 :=
  digitTest 101 19 522 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_117_22 : ¬ Immortal 117 22 :=
  digitTest 117 22 605 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_122_23 : ¬ Immortal 122 23 :=
  digitTest 122 23 631 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_133_25 : ¬ Immortal 133 25 :=
  digitTest 133 25 845 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_149_28 : ¬ Immortal 149 28 :=
  digitTest 149 28 770 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_165_31 : ¬ Immortal 165 31 :=
  digitTest 165 31 853 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_186_35 : ¬ Immortal 186 35 :=
  digitTest 186 35 962 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_197_37 : ¬ Immortal 197 37 :=
  digitTest 197 37 1018 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_213_40 : ¬ Immortal 213 40 :=
  digitTest 213 40 1101 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_218_41 : ¬ Immortal 218 41 :=
  digitTest 218 41 1127 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_229_43 : ¬ Immortal 229 43 :=
  digitTest 229 43 1183 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_245_46 : ¬ Immortal 245 46 :=
  digitTest 245 46 1266 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_250_47 : ¬ Immortal 250 47 :=
  digitTest 250 47 1292 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_277_52 : ¬ Immortal 277 52 :=
  digitTest 277 52 1431 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_293_55 : ¬ Immortal 293 55 :=
  digitTest 293 55 1514 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_325_61 : ¬ Immortal 325 61 :=
  digitTest 325 61 1679 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_346_65 : ¬ Immortal 346 65 :=
  digitTest 346 65 1788 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_357_67 : ¬ Immortal 357 67 :=
  digitTest 357 67 1844 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_373_70 : ¬ Immortal 373 70 :=
  digitTest 373 70 1927 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_378_71 : ¬ Immortal 378 71 :=
  digitTest 378 71 1953 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_405_76 : ¬ Immortal 405 76 :=
  digitTest 405 76 2092 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_453_85 : ¬ Immortal 453 85 :=
  digitTest 453 85 2340 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_485_91 : ¬ Immortal 485 91 :=
  digitTest 485 91 2505 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_506_95 : ¬ Immortal 506 95 :=
  digitTest 506 95 2614 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_533_100 : ¬ Immortal 533 100 :=
  digitTest 533 100 2753 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem dies_613_115 : ¬ Immortal 613 115 :=
  digitTest 613 115 3166 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 18000 in
private theorem small (n k : ℕ) (hk : 0 < k) (upper : k ≤ 120)
    (shape : k ≤ 12 ∨ n = 16*k/3) (lo : 14*k < 3*n) (hi : 3*n ≤ 16*k)
    (hl : ¬ (4*n < 19*k)) (hm : ¬ (((16*k+5*n)/2+1) < 16*k+n ∧ 16*k+5*n < 2*((16*k+5*n)/2+1) ∧ 3*((16*k+5*n)/2+1) < 22*k+8*n ∧ ((16*k+5*n)/2+1) < k+4*n)) (hu : ¬ (22*k+n < (max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) ∧ 3*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) < 40*k+8*n ∧ 8*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) < 55*k+31*n ∧ 31*k+20*n < 5*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) ∧ 85*k+46*n ≤ 12*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)))) : ¬ Immortal n k := by
  let E : List (ℕ × ℕ) := [(5,1),(10,2),(15,3),(16,3),(19,4),(20,4),(21,4),(24,5),(26,5),(30,6),(32,6),(34,7),(37,7),(38,8),(42,8),(48,9),(53,10),(58,11),(64,12),(69,13),(74,14),(80,15),(85,16),(90,17),(96,18),(101,19),(106,20),(112,21),(117,22),(122,23),(128,24),(133,25),(138,26),(144,27),(149,28),(160,30),(165,31),(170,32),(176,33),(186,35),(192,36),(197,37),(202,38),(213,40),(218,41),(224,42),(229,43),(240,45),(245,46),(250,47),(256,48),(266,50),(272,51),(277,52),(293,55),(298,56),(304,57),(320,60),(325,61),(330,62),(346,65),(352,66),(357,67),(373,70),(378,71),(384,72),(400,75),(405,76),(426,80),(432,81),(453,85),(458,86),(480,90),(485,91),(506,95),(512,96),(533,100),(560,105),(586,110),(613,115),(640,120)]
  let C := fun n k : ℕ => 0 < k ∧ 14*k < 3*n ∧ 3*n ≤ 16*k ∧ ¬ (4*n < 19*k) ∧ ¬ (((16*k+5*n)/2+1) < 16*k+n ∧ 16*k+5*n < 2*((16*k+5*n)/2+1) ∧ 3*((16*k+5*n)/2+1) < 22*k+8*n ∧ ((16*k+5*n)/2+1) < k+4*n) ∧ ¬ (22*k+n < (max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) ∧ 3*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) < 40*k+8*n ∧ 8*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) < 55*k+31*n ∧ 31*k+20*n < 5*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) ∧ 85*k+46*n ≤ 12*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)))
  have hC : C n k := ⟨hk,lo,hi,hl,hm,hu⟩
  have ha : (n,k) ∈ E := by
    rcases shape with a|b
    · have h : ∀ j : Fin 13, ∀ i : Fin 65, C i.val j.val → (i.val,j.val) ∈ E := by
        dsimp only [C,E]; decide +kernel
      exact h ⟨k,by omega⟩ ⟨n,by omega⟩ hC
    · subst n
      have h : ∀ j : Fin 121, C (16*j.val/3) j.val → (16*j.val/3,j.val) ∈ E := by
        dsimp only [C,E]; decide +kernel
      exact h ⟨k,by omega⟩ hC
  have result : ∀ p ∈ E, ¬ Immortal p.1 p.2 := by
    intro p hp
    simp only [E,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dies_5_1
    · exact fun h => dies_5_1 (HofstadterBlocks.project_dilation 2 5 1 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_5_1 (HofstadterBlocks.project_dilation 3 5 1 (by decide) (by decide) (by decide) h)
    · exact dies_16_3
    · exact dies_19_4
    · exact fun h => dies_5_1 (HofstadterBlocks.project_dilation 4 5 1 (by decide) (by decide) (by decide) h)
    · exact dies_21_4
    · exact dies_24_5
    · exact dies_26_5
    · exact fun h => dies_5_1 (HofstadterBlocks.project_dilation 6 5 1 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 2 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_34_7
    · exact dies_37_7
    · exact fun h => dies_19_4 (HofstadterBlocks.project_dilation 2 19 4 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_21_4 (HofstadterBlocks.project_dilation 2 21 4 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 3 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_53_10
    · exact dies_58_11
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 4 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_69_13
    · exact fun h => dies_37_7 (HofstadterBlocks.project_dilation 2 37 7 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 5 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_85_16
    · exact dies_90_17
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 6 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_101_19
    · exact fun h => dies_53_10 (HofstadterBlocks.project_dilation 2 53 10 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 7 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_117_22
    · exact dies_122_23
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 8 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_133_25
    · exact fun h => dies_69_13 (HofstadterBlocks.project_dilation 2 69 13 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 9 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_149_28
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 10 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_165_31
    · exact fun h => dies_85_16 (HofstadterBlocks.project_dilation 2 85 16 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 11 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_186_35
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 12 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_197_37
    · exact fun h => dies_101_19 (HofstadterBlocks.project_dilation 2 101 19 (by decide) (by decide) (by decide) h)
    · exact dies_213_40
    · exact dies_218_41
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 14 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_229_43
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 15 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_245_46
    · exact dies_250_47
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 16 16 3 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_133_25 (HofstadterBlocks.project_dilation 2 133 25 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 17 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_277_52
    · exact dies_293_55
    · exact fun h => dies_149_28 (HofstadterBlocks.project_dilation 2 149 28 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 19 16 3 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 20 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_325_61
    · exact fun h => dies_165_31 (HofstadterBlocks.project_dilation 2 165 31 (by decide) (by decide) (by decide) h)
    · exact dies_346_65
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 22 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_357_67
    · exact dies_373_70
    · exact dies_378_71
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 24 16 3 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 25 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_405_76
    · exact fun h => dies_213_40 (HofstadterBlocks.project_dilation 2 213 40 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 27 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_453_85
    · exact fun h => dies_229_43 (HofstadterBlocks.project_dilation 2 229 43 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 30 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_485_91
    · exact dies_506_95
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 32 16 3 (by decide) (by decide) (by decide) h)
    · exact dies_533_100
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 35 16 3 (by decide) (by decide) (by decide) h)
    · exact fun h => dies_293_55 (HofstadterBlocks.project_dilation 2 293 55 (by decide) (by decide) (by decide) h)
    · exact dies_613_115
    · exact fun h => dies_16_3 (HofstadterBlocks.project_dilation 40 16 3 (by decide) (by decide) (by decide) h)
  exact result _ ha

-- Every trajectory with initial parameters in the closed interval [14/3,16/3] dies.
theorem mortalityBand (n k : ℕ) (hk : 0 < k) (kn : k ≤ n)
    (lo : 14*k ≤ 3*n) (hi : 3*n ≤ 16*k) : ¬ Immortal n k := by
  intro h
  by_cases eq : 14*k = 3*n
  · have knum : k = (k/3)*3 := by omega
    have nnum : n = (k/3)*14 := by omega
    apply dies_14_3
    apply HofstadterBlocks.project_dilation (k/3) 14 3 (by omega) (by decide) (by decide)
    simpa only [← nnum, ← knum] using h
  obtain ⟨F,init,step⟩ := extendTrajectory kn h
  by_cases hl : 4*n < 19*k
  · apply lowerSeam k n (4*(n:ℤ)+3*k) (by omega) (by omega) rfl F init step
  by_cases hm : ((16*k+5*n)/2+1) < 16*k+n ∧ 16*k+5*n < 2*((16*k+5*n)/2+1) ∧ 3*((16*k+5*n)/2+1) < 22*k+8*n ∧ ((16*k+5*n)/2+1) < k+4*n
  · obtain ⟨a,b,c,d⟩ := hm
    exact middle k n (((16*k+5*n)/2+1) : ℕ) (by exact_mod_cast hk) (by exact_mod_cast a) (by exact_mod_cast b)
      (by exact_mod_cast c) (by exact_mod_cast d) F init step
  by_cases hu : 22*k+n < (max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) ∧ 3*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) < 40*k+8*n ∧ 8*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) < 55*k+31*n ∧ 31*k+20*n < 5*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) ∧ 85*k+46*n ≤ 12*(max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12))
  · obtain ⟨a,b,c,d,e⟩ := hu
    exact upperSeam k n ((max (max (22*k+n+1) ((31*k+20*n)/5+1)) ((85*k+46*n+11)/12)) : ℕ) (by exact_mod_cast hk) (by exact_mod_cast a) (by exact_mod_cast b)
      (by exact_mod_cast c) (by exact_mod_cast d) (by exact_mod_cast e) F init step
  have shape : k ≤ 12 ∨ n = 16*k/3 := by clear * - hk lo hi hl hm; omega
  have bound : k ≤ 120 := by
    clear * - hk lo hi shape hu
    rcases shape with hs|hs
    · omega
    · simp only [max_def] at hu
      split_ifs at hu <;> omega
  exact small n k hk bound shape (by omega) hi hl hm hu h

/-- Primitive off-ray pairs below the certified mortality interval. -/
def H1 : Prop := ∀ n k : ℕ, 0 < k → k ≤ n → n.Coprime k →
  n ≠ 2*k → n ≠ 4*k → ¬ (k=1 ∧ (n=1 ∨ n=3 ∨ n=5)) → 3*n < 14*k → ¬ Immortal n k

/-- Primitive parameter pairs above the certified mortality interval. -/
def H2 : Prop := ∀ n k : ℕ, 0 < k → n.Coprime k → 16*k < 3*n → ¬ Immortal n k

theorem main : H1 → H2 → OMA.R_oeis_a240821_R1.H2 := by
  intro low high n k hk kn cp h2 h4 exceptions
  by_cases below : 3*n < 14*k
  · exact low n k hk kn cp h2 h4 exceptions below
  by_cases above : 16*k < 3*n
  · exact high n k hk cp above
  exact mortalityBand n k hk kn (by omega) (by omega)

end OMA.R_oeis_a240821_R1_H2_R1
