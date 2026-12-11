import OMAStatements.S_mo_214990

namespace OMA.P_mo_214990

open OMA.S_mo_214990

/-! ### Part 1: Koszul signs, module sums, and `IsMultilinear` helpers -/

private theorem koszulSign_add (a b : Int) :
    koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
  · have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
    simp [ha, hb, hab]

private theorem koszulSign_sub_one (a : Int) :
    koszulSign (a - 1) = -koszulSign a := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have h1 : (a - 1) % 2 = 1 := by omega
    simp [ha, h1]
  · have h1 : (a - 1) % 2 = 0 := by omega
    simp [ha, h1]

private theorem koszulSign_add_one (a : Int) :
    koszulSign (a + 1) = -koszulSign a := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have h1 : (a + 1) % 2 = 1 := by omega
    simp [ha, h1]
  · have h1 : (a + 1) % 2 = 0 := by omega
    simp [ha, h1]

private theorem koszulSign_sq (a : Int) :
    koszulSign a * koszulSign a = 1 := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha <;> simp [ha]

private theorem add_zero_mod (M : GradedMod) (x : M.B) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem add_neg_self_eq_zero (M : GradedMod) (x : M.B) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg_cancel]

private theorem smul_neg_one (M : GradedMod) (a : Int) (x : M.B) :
    M.smul (-a) x = M.neg (M.smul a x) := by
  have h : -a = (-1) * a := by omega
  rw [h, ← M.smul_assoc, M.neg_one_smul]

private theorem add_smul_zero (M : GradedMod) (a b : Int) (h : a + b = 0) (x : M.B) :
    M.add (M.smul a x) (M.smul b x) = M.zero := by
  have hb : b = -a := by omega
  rw [hb, smul_neg_one, M.add_neg_cancel]

private theorem sumMod_zero (M : GradedMod) (bound : Nat) (f : Nat → M.B)
    (h : ∀ i, i < bound → f i = M.zero) : sumMod M bound f = M.zero := by
  induction bound with
  | zero => rfl
  | succ k ih =>
    simp only [sumMod]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), M.zero_add]

private theorem sumMod_add (M : GradedMod) (bound : Nat) (f g : Nat → M.B) :
    sumMod M bound (fun i => M.add (f i) (g i)) =
      M.add (sumMod M bound f) (sumMod M bound g) := by
  induction bound with
  | zero => simp [sumMod, M.zero_add]
  | succ k ih =>
    simp only [sumMod, ih]
    rw [M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc, M.add_comm (sumMod M k g) (f k), M.add_assoc]

private theorem sumMod_smul (M : GradedMod) (bound : Nat) (a : Int) (f : Nat → M.B) :
    sumMod M bound (fun i => M.smul a (f i)) = M.smul a (sumMod M bound f) := by
  induction bound with
  | zero => simp [sumMod, M.smul_zero]
  | succ k ih => simp only [sumMod, ih, M.smul_add]

private theorem sumMod_congr (M : GradedMod) {bound : Nat} {f g : Nat → M.B}
    (h : ∀ i, i < bound → f i = g i) : sumMod M bound f = sumMod M bound g := by
  induction bound with
  | zero => rfl
  | succ k ih =>
    simp only [sumMod]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumMod_swap (M : GradedMod) (n m : Nat) (f : Nat → Nat → M.B) :
    sumMod M n (fun i => sumMod M m (fun j => f i j)) =
      sumMod M m (fun j => sumMod M n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumMod]
    symm
    exact sumMod_zero M m _ (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumMod, ih, ← sumMod_add]

private theorem sumMod_filter_split (M : GradedMod) (n : Nat) (p : Nat → Bool) (f : Nat → M.B) :
    sumMod M n f = M.add
      (sumMod M n (fun i => if p i then f i else M.zero))
      (sumMod M n (fun i => if !p i then f i else M.zero)) := by
  rw [← sumMod_add]
  apply sumMod_congr
  intro i _
  cases p i
  · simp [M.zero_add]
  · simp [add_zero_mod]

private theorem sumMod_shift_zero (M : GradedMod) (a b : Nat) (f : Nat → M.B) :
    sumMod M (a + b) (fun i => if a ≤ i then f (i - a) else M.zero) = sumMod M b f := by
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    apply sumMod_zero
    intro i hi
    have hnot : ¬(a ≤ i) := by omega
    simp [hnot]
  | succ k ih =>
    have heq : a + (k + 1) = (a + k) + 1 := by omega
    rw [heq]
    simp only [sumMod]
    rw [ih]
    have hle : a ≤ a + k := Nat.le_add_right a k
    have hsub : a + k - a = k := by omega
    simp [hle, hsub]

private theorem sumMod_eq_of_le (M : GradedMod) {k m : Nat} (hkm : k ≤ m) (f : Nat → M.B)
    (hz : ∀ i, k ≤ i → i < m → f i = M.zero) : sumMod M k f = sumMod M m f := by
  induction hkm with
  | refl => rfl
  | @step m' h ih =>
    simp only [sumMod]
    rw [ih (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2)),
        hz m' h (Nat.lt_succ_self m'), add_zero_mod]

private theorem sumMod_triangle (M : GradedMod) (m : Nat) (f : Nat → Nat → M.B) :
    sumMod M m (fun a => sumMod M (m - a) (fun b => f a b)) =
      sumMod M m (fun s => sumMod M (s + 1) (fun a => f a (s - a))) := by
  induction m with
  | zero => simp [sumMod]
  | succ k ih =>
    have hL : sumMod M (k + 1) (fun a => sumMod M (k + 1 - a) (fun b => f a b)) =
        M.add
          (sumMod M k (fun a => sumMod M (k - a) (fun b => f a b)))
          (sumMod M (k + 1) (fun a => f a (k - a))) := by
      have h1 : sumMod M (k + 1) (fun a => sumMod M (k + 1 - a) (fun b => f a b)) =
          M.add
            (sumMod M k (fun a => sumMod M ((k - a) + 1) (fun b => f a b)))
            (f k 0) := by
        change M.add (sumMod M k (fun a => sumMod M (k + 1 - a) (fun b => f a b)))
            (sumMod M (k + 1 - k) (fun b => f k b)) = _
        congr 1
        · apply sumMod_congr
          intro a ha
          have heq : k + 1 - a = (k - a) + 1 := by omega
          rw [heq]
        · rw [show k + 1 - k = 1 by omega]
          simp [sumMod, M.zero_add]
      rw [h1]
      have h2 : sumMod M k (fun a => sumMod M ((k - a) + 1) (fun b => f a b)) =
          M.add
            (sumMod M k (fun a => sumMod M (k - a) (fun b => f a b)))
            (sumMod M k (fun a => f a (k - a))) := by
        rw [← sumMod_add]
        rfl
      rw [h2, M.add_assoc]
      congr 1
      simp only [sumMod, Nat.sub_self]
    rw [hL, ih]
    rfl

private theorem multilinear_sumMod (A : GradedDGA) (φ : List A.B → A.B) (hml : IsMultilinear A φ)
    (pfx sfx : List A.B) (bound : Nat) (f : Nat → A.B) :
    sumMod A.toGradedMod bound (fun i => φ (pfx ++ [f i] ++ sfx)) =
      φ (pfx ++ [sumMod A.toGradedMod bound f] ++ sfx) := by
  induction bound with
  | zero => simpa [sumMod] using (hml.1 pfx sfx).symm
  | succ k ih => simp only [sumMod, ih, hml.2.1]

private theorem sumMod_succ_front (M : GradedMod) (k : Nat) (f : Nat → M.B) :
    sumMod M (k + 1) f = M.add (f 0) (sumMod M k (fun i => f (i + 1))) := by
  induction k with
  | zero => simp [sumMod, M.zero_add, add_zero_mod]
  | succ m ih =>
    change M.add (sumMod M (m + 1) f) (f (m + 1)) =
      M.add (f 0) (M.add (sumMod M m (fun i => f (i + 1))) (f (m + 1)))
    rw [ih, M.add_assoc]

/-! ### Part 2: `dgaToAInf` multilinearity, degree, and Stasheff identity -/

private theorem shiftedDegSum_append (M : GradedMod) (xs ys : List M.B) :
    shiftedDegSum M (xs ++ ys) = shiftedDegSum M xs + shiftedDegSum M ys := by
  induction xs with
  | nil => simp [shiftedDegSum]
  | cons a t ih => simp [shiftedDegSum, ih]; omega

private theorem dgaToAInf_zero_slot (A : GradedDGA) (pfx sfx : List A.B) :
    dgaToAInf A (pfx ++ [A.zero] ++ sfx) = A.zero := by
  rcases pfx with _ | ⟨p1, _ | ⟨p2, ps⟩⟩ <;> rcases sfx with _ | ⟨s1, _ | ⟨s2, ss⟩⟩ <;>
  simp [dgaToAInf, A.d_zero, A.zero_mul, A.mul_zero, A.smul_zero]

private theorem dgaToAInf_deg (A : GradedDGA) (w : List A.B) (hw : w.length = 1 ∨ w.length = 2) :
    A.deg (dgaToAInf A w) - 1 = shiftedDegSum A.toGradedMod w + 1 := by
  rcases hw with h | h
  · rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at h
    · simp [dgaToAInf, shiftedDegSum, A.deg_d]
    · simp at h
  · rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp at h
    · simp at h
    · simp [dgaToAInf, shiftedDegSum, A.deg_smul, A.deg_mul]; omega
    · simp at h

private theorem dgaToAInf_stasheff (A : GradedDGA) (xs : List A.B) :
    stasheffSum A.toGradedMod (dgaToAInf A) xs = A.zero := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩
  · simp [stasheffSum, sumMod]
  · simp [stasheffSum, sumMod, dgaToAInf, shiftedDegSum, koszulSign,
      A.zero_add, A.one_smul, A.d_sq]
  · simp only [stasheffSum, List.length_cons, List.length_nil]
    have h0 : sumMod A.toGradedMod (2 - 0) (fun s0 =>
        let s := s0 + 1
        let pfx := [x, y].take 0
        let mid := ([x, y].drop 0).take s
        let sfx := [x, y].drop (0 + s)
        A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx)) (dgaToAInf A (pfx ++ [dgaToAInf A mid] ++ sfx))) =
        A.add
          (A.smul (koszulSign (A.deg x)) (A.mul (A.d x) y))
          (A.add
            (A.smul (-koszulSign (A.deg x)) (A.mul (A.d x) y))
            (A.mul x (A.d y))) := by
      simp only [sumMod, List.take_zero, List.drop_zero, Nat.zero_add,
        shiftedDegSum, koszulSign, Int.zero_emod, ↓reduceIte, A.one_smul, A.zero_add]
      have hd : dgaToAInf A [A.d x, y] = A.smul (-koszulSign (A.deg x)) (A.mul (A.d x) y) := by
        simp [dgaToAInf, A.deg_d, koszulSign_add_one]
      have hl : dgaToAInf A [A.smul (koszulSign (A.deg x)) (A.mul x y)] =
          A.add (A.smul (koszulSign (A.deg x)) (A.mul (A.d x) y)) (A.mul x (A.d y)) := by
        simp only [dgaToAInf, A.d_smul, A.leibniz, A.smul_add, A.smul_assoc, koszulSign_sq, A.one_smul]
      change A.add (dgaToAInf A [A.d x, y]) (dgaToAInf A [A.smul (koszulSign (A.deg x)) (A.mul x y)]) = _
      rw [hd, hl, ← A.add_assoc, A.add_comm (A.smul (-koszulSign (A.deg x)) _), A.add_assoc]; rfl
    have h1 : sumMod A.toGradedMod (2 - 1) (fun s0 =>
        let s := s0 + 1
        let pfx := [x, y].take 1
        let mid := ([x, y].drop 1).take s
        let sfx := [x, y].drop (1 + s)
        A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx)) (dgaToAInf A (pfx ++ [dgaToAInf A mid] ++ sfx))) =
        A.smul (-1) (A.mul x (A.d y)) := by
      simp only [sumMod, List.take, List.drop, List.cons_append, List.nil_append,
        A.zero_add, dgaToAInf, shiftedDegSum, Int.add_zero]
      rw [koszulSign_sub_one, A.smul_assoc]
      have hsq : -koszulSign (A.deg x) * koszulSign (A.deg x) = -1 := by
        rw [Int.neg_mul, koszulSign_sq]
      rw [hsq]
    simp only [sumMod, h0, h1, A.zero_add]
    rw [A.add_assoc, A.add_assoc, A.neg_one_smul, A.add_neg_cancel, add_zero_mod]
    exact add_smul_zero A.toGradedMod (koszulSign (A.deg x)) (-koszulSign (A.deg x)) (by omega) _
  · simp only [stasheffSum, List.length_cons, List.length_nil]
    have h0 : sumMod A.toGradedMod (3 - 0) (fun s0 =>
        let s := s0 + 1
        let pfx := [x, y, z].take 0
        let mid := ([x, y, z].drop 0).take s
        let sfx := [x, y, z].drop (0 + s)
        A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx)) (dgaToAInf A (pfx ++ [dgaToAInf A mid] ++ sfx))) =
        A.smul (koszulSign (A.deg y)) (A.mul (A.mul x y) z) := by
      simp only [sumMod, List.take, List.drop, List.nil_append, List.cons_append,
        shiftedDegSum, koszulSign, Int.zero_emod, ↓reduceIte, A.one_smul, A.zero_add]
      simp only [dgaToAInf, A.d_zero, A.zero_add, add_zero_mod]
      simp only [A.deg_smul, A.deg_mul, A.smul_mul, A.smul_assoc, koszulSign_add]
      have hmul : koszulSign (A.deg x) * koszulSign (A.deg y) * koszulSign (A.deg x) = koszulSign (A.deg y) := by
        rw [Int.mul_comm (koszulSign (A.deg x)) (koszulSign (A.deg y)), Int.mul_assoc, koszulSign_sq, Int.mul_one]
      rw [hmul]; rfl
    have h1 : sumMod A.toGradedMod (3 - 1) (fun s0 =>
        let s := s0 + 1
        let pfx := [x, y, z].take 1
        let mid := ([x, y, z].drop 1).take s
        let sfx := [x, y, z].drop (1 + s)
        A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx)) (dgaToAInf A (pfx ++ [dgaToAInf A mid] ++ sfx))) =
        A.smul (-koszulSign (A.deg y)) (A.mul x (A.mul y z)) := by
      simp only [sumMod, List.take, List.drop, List.nil_append, List.cons_append,
        shiftedDegSum, Int.add_zero, A.zero_add]
      simp only [dgaToAInf, A.smul_zero, A.zero_add]
      simp only [A.mul_smul, A.smul_assoc, koszulSign_sub_one]
      have hmul : -koszulSign (A.deg x) * (koszulSign (A.deg x) * koszulSign (A.deg y)) = -koszulSign (A.deg y) := by
        rw [← Int.mul_assoc, Int.neg_mul, koszulSign_sq]
        omega
      rw [hmul]
    have h2 : sumMod A.toGradedMod (3 - 2) (fun s0 =>
        let s := s0 + 1
        let pfx := [x, y, z].take 2
        let mid := ([x, y, z].drop 2).take s
        let sfx := [x, y, z].drop (2 + s)
        A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx)) (dgaToAInf A (pfx ++ [dgaToAInf A mid] ++ sfx))) =
        A.zero := by
      simp [sumMod, dgaToAInf, A.smul_zero, A.zero_add]
    simp only [sumMod, h0, h1, h2, A.zero_add, add_zero_mod, A.mul_assoc]
    exact add_smul_zero A.toGradedMod (koszulSign (A.deg y)) (-koszulSign (A.deg y)) (by omega) _
  · unfold stasheffSum
    apply sumMod_zero
    intro r hr
    apply sumMod_zero
    intro s0 hs0
    dsimp only
    have hterm : dgaToAInf A ((x :: y :: z :: w :: ws).take r ++
        [dgaToAInf A (((x :: y :: z :: w :: ws).drop r).take (s0 + 1))] ++
        (x :: y :: z :: w :: ws).drop (r + (s0 + 1))) = A.zero := by
      let L := x :: y :: z :: w :: ws
      have hlen : L.length ≥ 4 := by simp [L]
      by_cases hs : s0 + 1 ≤ 2
      · have htake : (L.take r).length = r := List.length_take_of_le (Nat.le_of_lt hr)
        have hdrop : (L.drop (r + (s0 + 1))).length = L.length - (r + (s0 + 1)) := List.length_drop
        have htot : (L.take r ++ [dgaToAInf A ((L.drop r).take (s0 + 1))] ++ L.drop (r + (s0 + 1))).length ≥ 3 := by
          simp only [List.length_append, List.length_singleton, htake, hdrop]
          omega
        rcases harg : L.take r ++ [dgaToAInf A ((L.drop r).take (s0 + 1))] ++ L.drop (r + (s0 + 1)) with
          _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, as⟩⟩⟩
        · simp [harg] at htot
        · simp [harg] at htot
        · simp [harg] at htot
        · rfl
      · have hmidlen : ((L.drop r).take (s0 + 1)).length = s0 + 1 := by
          simp only [L, List.length_take, List.length_drop]
          have hr' : r < (x :: y :: z :: w :: ws).length := hr
          have hs0' : s0 < (x :: y :: z :: w :: ws).length - r := hs0
          omega
        have hmid0 : dgaToAInf A ((L.drop r).take (s0 + 1)) = A.zero := by
          rcases hmid : (L.drop r).take (s0 + 1) with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, as⟩⟩⟩
          · simp [hmid] at hmidlen
          · simp [hmid] at hmidlen; omega
          · simp [hmid] at hmidlen; omega
          · rfl
        rw [hmid0]
        exact dgaToAInf_zero_slot A _ _
    rw [hterm, A.smul_zero]

/-! ### Part 3: Coalgebra identities on `T(B[1])` and `T_+(B[1])` -/

private theorem deconcat_head {α : Type} (w : List α) :
    ((deconcat w).map (fun p => (counit p.1, p.2))).head? = some (1, w) := by
  unfold deconcat
  rw [List.map_map, List.range_succ_eq_map, List.map_cons]
  simp [counit]

private theorem deconcat_getLast {α : Type} (w : List α) :
    ((deconcat w).map (fun p => (p.1, counit p.2))).getLast? = some (w, 1) := by
  unfold deconcat
  rw [List.map_map, List.range_succ, List.map_append, List.map_singleton, List.getLast?_append]
  simp [counit]

private theorem mem_deconcat {α : Type} (w u v : List α) :
    (u, v) ∈ deconcat w ↔ u ++ v = w := by
  unfold deconcat
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, h⟩
    have h1 : w.take i = u := (Prod.mk.inj h).1
    have h2 : w.drop i = v := (Prod.mk.inj h).2
    rw [← h1, ← h2, List.take_append_drop]
  · intro h
    refine ⟨u.length, ?_, ?_⟩
    · rw [List.mem_range, ← h, List.length_append]
      omega
    · rw [← h]
      simp

private theorem mem_deconcatPos {α : Type} (w u v : List α) :
    (u, v) ∈ deconcatPos w ↔ u ≠ [] ∧ v ≠ [] ∧ u ++ v = w := by
  unfold deconcatPos
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [List.mem_range] at hj
    have h1 : w.take (j + 1) = u := (Prod.mk.inj h).1
    have h2 : w.drop (j + 1) = v := (Prod.mk.inj h).2
    refine ⟨?_, ?_, ?_⟩
    · intro hu; rw [← h1] at hu
      have : (w.take (j + 1)).length = 0 := by rw [hu]; rfl
      rw [List.length_take] at this; omega
    · intro hv; rw [← h2] at hv
      have : (w.drop (j + 1)).length = 0 := by rw [hv]; rfl
      rw [List.length_drop] at this; omega
    · rw [← h1, ← h2, List.take_append_drop]
  · rintro ⟨hu, hv, huv⟩
    have hu_len : 1 ≤ u.length := by cases u with | nil => contradiction | cons _ _ => simp
    have hv_len : 1 ≤ v.length := by cases v with | nil => contradiction | cons _ _ => simp
    refine ⟨u.length - 1, ?_, ?_⟩
    · rw [List.mem_range, ← huv, List.length_append]
      omega
    · have h1 : u.length - 1 + 1 = u.length := by omega
      rw [h1, ← huv]
      simp

private theorem deconcat_coassoc {α : Type} (w u v z : List α) :
    (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
      (deconcat p.1).map (fun q => (q.1, (q.2, p.2)))) ↔
    (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
      (deconcat p.2).map (fun q => (p.1, (q.1, q.2)))) := by
  have hL : (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
      (deconcat p.1).map (fun q => (q.1, (q.2, p.2)))) ↔ u ++ v ++ z = w := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨p1, p2⟩, hp, hq⟩
      rw [List.mem_map] at hq
      rcases hq with ⟨⟨q1, q2⟩, hq_mem, hq_eq⟩
      have h1 : q1 = u := (Prod.mk.inj hq_eq).1
      have h2 : q2 = v := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
      have h3 : p2 = z := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
      rw [mem_deconcat] at hp hq_mem
      rw [← h1, ← h2, ← h3, hq_mem, hp]
    · intro h
      refine ⟨(u ++ v, z), (mem_deconcat w (u ++ v) z).mpr h, ?_⟩
      rw [List.mem_map]
      exact ⟨(u, v), (mem_deconcat (u ++ v) u v).mpr rfl, rfl⟩
  have hR : (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
      (deconcat p.2).map (fun q => (p.1, (q.1, q.2)))) ↔ u ++ v ++ z = w := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨p1, p2⟩, hp, hq⟩
      rw [List.mem_map] at hq
      rcases hq with ⟨⟨q1, q2⟩, hq_mem, hq_eq⟩
      have h1 : p1 = u := (Prod.mk.inj hq_eq).1
      have h2 : q1 = v := (Prod.mk.inj (Prod.mk.inj hq_eq).2).1
      have h3 : q2 = z := (Prod.mk.inj (Prod.mk.inj hq_eq).2).2
      rw [mem_deconcat] at hp hq_mem
      rw [← h1, ← h2, ← h3, List.append_assoc, hq_mem, hp]
    · intro h
      refine ⟨(u, v ++ z), (mem_deconcat w u (v ++ z)).mpr (by simpa [List.append_assoc] using h), ?_⟩
      rw [List.mem_map]
      exact ⟨(v, z), (mem_deconcat (v ++ z) v z).mpr rfl, rfl⟩
  rw [hL, hR]

/-! ### Part 4: Bar codifferential `D² = 0` under multilinear evaluation -/

private theorem evalWordSum_append (A : GradedDGA) (φ : List A.B → A.B) (L₁ L₂ : List (Int × List A.B)) :
    evalWordSum A φ (L₁ ++ L₂) = A.add (evalWordSum A φ L₁) (evalWordSum A φ L₂) := by
  induction L₁ with
  | nil => simp [evalWordSum, A.zero_add]
  | cons a t ih =>
    simp only [List.cons_append, evalWordSum, ih, A.add_assoc]

private theorem evalWordSum_map_smul (A : GradedDGA) (φ : List A.B → A.B) (c : Int)
    (L : List (Int × List A.B)) :
    evalWordSum A φ (L.map (fun (c', w') => (c * c', w'))) = A.smul c (evalWordSum A φ L) := by
  induction L with
  | nil => simp [evalWordSum, A.smul_zero]
  | cons a t ih =>
    simp only [List.map_cons, evalWordSum, ih, A.smul_add, A.smul_assoc]

private theorem evalWordSum_flatMap (A : GradedDGA) (φ : List A.B → A.B) {α : Type}
    (L : List α) (f : α → List (Int × List A.B)) :
    evalWordSum A φ (L.flatMap f) =
      sumMod A.toGradedMod L.length (fun i =>
        if h : i < L.length then evalWordSum A φ (f (L[i]'h)) else A.zero) := by
  induction L with
  | nil => simp [evalWordSum, sumMod]
  | cons x xs ih =>
    simp only [List.flatMap_cons, evalWordSum_append, ih, List.length_cons]
    rw [sumMod_succ_front]
    simp

private theorem evalWordSum_map_word (A : GradedDGA) (φ : List A.B → A.B) (n : Nat)
    (f : Nat → Int × List A.B) :
    evalWordSum A φ ((List.range n).map f) =
      sumMod A.toGradedMod n (fun i => A.smul (f i).1 (φ (f i).2)) := by
  induction n with
  | zero => simp [evalWordSum, sumMod]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalWordSum_append, ih]
    simp [sumMod, evalWordSum, add_zero_mod]

private theorem evalWordSum_barDiffWord (A : GradedDGA) (φ : List A.B → A.B) (w : List A.B) :
    evalWordSum A φ (barDiffWord A w) =
      sumMod A.toGradedMod w.length (fun r =>
        sumMod A.toGradedMod (w.length - r) (fun s0 =>
          let s := s0 + 1
          let pfx := w.take r
          let mid := (w.drop r).take s
          let sfx := w.drop (r + s)
          A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx))
            (φ (pfx ++ [dgaToAInf A mid] ++ sfx)))) := by
  unfold barDiffWord
  rw [evalWordSum_flatMap]
  simp only [List.length_range]
  apply sumMod_congr
  intro r hr
  simp only [hr, ↓reduceDIte, List.getElem_range]
  rw [evalWordSum_map_word]

private theorem evalWordSum_barDiffSqWord (A : GradedDGA) (φ : List A.B → A.B)
    (hml : IsMultilinear A φ) (w : List A.B) :
    evalWordSum A φ (barDiffSqWord A w) = A.zero := by
  unfold barDiffSqWord
  let n := w.length
  -- First express evalWordSum of barDiffSqWord via barDiffWord
  have hflat : evalWordSum A φ ((barDiffWord A w).flatMap (fun (c, w') =>
      (barDiffWord A w').map (fun (c', w'') => (c * c', w'')))) =
      sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          let s₁ := s0₁ + 1
          let pfx₁ := w.take r₁
          let mid₁ := (w.drop r₁).take s₁
          let sfx₁ := w.drop (r₁ + s₁)
          let w' := pfx₁ ++ [dgaToAInf A mid₁] ++ sfx₁
          A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx₁))
            (evalWordSum A φ (barDiffWord A w')))) := by
    unfold barDiffWord
    rw [List.flatMap_assoc]
    rw [evalWordSum_flatMap]
    simp only [List.length_range]
    apply sumMod_congr
    intro r₁ hr₁
    simp only [hr₁, ↓reduceDIte, List.getElem_range]
    rw [evalWordSum_flatMap]
    simp only [List.length_map, List.length_range]
    apply sumMod_congr
    intro s0₁ hs0₁
    simp only [hs0₁, ↓reduceDIte, List.getElem_map, List.getElem_range]
    exact evalWordSum_map_smul A φ _ _
  rw [hflat]
  -- For each (r₁, s0₁), split the inner barDiffWord into Left, Nested, Right
  let innerTerm (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
    let s₁ := s0₁ + 1
    let pfx₁ := w.take r₁
    let mid₁ := (w.drop r₁).take s₁
    let sfx₁ := w.drop (r₁ + s₁)
    let w' := pfx₁ ++ [dgaToAInf A mid₁] ++ sfx₁
    let s₂ := s0₂ + 1
    let pfx₂ := w'.take r₂
    let mid₂ := (w'.drop r₂).take s₂
    let sfx₂ := w'.drop (r₂ + s₂)
    A.smul (koszulSign (shiftedDegSum A.toGradedMod pfx₁) *
        koszulSign (shiftedDegSum A.toGradedMod pfx₂))
      (φ (pfx₂ ++ [dgaToAInf A mid₂] ++ sfx₂))
  have hinner_rewrite : ∀ r₁, r₁ < n → ∀ s0₁, s0₁ < n - r₁ →
      A.smul (koszulSign (shiftedDegSum A.toGradedMod (w.take r₁)))
        (evalWordSum A φ (barDiffWord A (w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))] ++ w.drop (r₁ + (s0₁ + 1))))) =
      sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
        sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => innerTerm r₁ s0₁ r₂ s0₂)) := by
    intro r₁ hr₁ s0₁ hs0₁
    rw [evalWordSum_barDiffWord]
    let w' := w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))] ++ w.drop (r₁ + (s0₁ + 1))
    have hlen' : w'.length = n - s0₁ := by
      simp only [w', List.length_append, List.length_singleton, List.length_take, List.length_drop]
      omega
    rw [hlen', ← sumMod_smul]
    apply sumMod_congr
    intro r₂ _
    rw [← sumMod_smul]
    apply sumMod_congr
    intro s0₂ _
    simp only [innerTerm, A.smul_assoc]
  have hstep1 : sumMod A.toGradedMod n (fun r₁ =>
      sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
        A.smul (koszulSign (shiftedDegSum A.toGradedMod (w.take r₁)))
          (evalWordSum A φ (barDiffWord A (w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))] ++ w.drop (r₁ + (s0₁ + 1))))))) =
      sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => innerTerm r₁ s0₁ r₂ s0₂)))) := by
    apply sumMod_congr
    intro r₁ hr₁
    apply sumMod_congr
    intro s0₁ hs0₁
    exact hinner_rewrite r₁ hr₁ s0₁ hs0₁
  rw [hstep1]
  -- Split inner sum into: (A) r₂ + s₀₂ + 1 ≤ r₁ (Left), (B) r₂ ≤ r₁ < r₂ + s₀₂ + 1 (Nested), (C) r₁ < r₂ (Right)
  let termL (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
    if r₂ + (s0₂ + 1) ≤ r₁ then innerTerm r₁ s0₁ r₂ s0₂ else A.zero
  let termN (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
    if r₂ ≤ r₁ ∧ r₁ < r₂ + (s0₂ + 1) then innerTerm r₁ s0₁ r₂ s0₂ else A.zero
  let termR (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
    if r₁ < r₂ then innerTerm r₁ s0₁ r₂ s0₂ else A.zero
  have hsplit_inner : ∀ r₁ s0₁,
      sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
        sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => innerTerm r₁ s0₁ r₂ s0₂)) =
      A.add
        (sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
          sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termN r₁ s0₁ r₂ s0₂)))
        (A.add
          (sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termL r₁ s0₁ r₂ s0₂)))
          (sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termR r₁ s0₁ r₂ s0₂)))) := by
    intro r₁ s0₁
    rw [← sumMod_add, ← sumMod_add]
    apply sumMod_congr
    intro r₂ _
    rw [← sumMod_add, ← sumMod_add]
    apply sumMod_congr
    intro s0₂ _
    simp only [termN, termL, termR]
    by_cases h1 : r₂ ≤ r₁ ∧ r₁ < r₂ + (s0₂ + 1)
    · have h2 : ¬(r₂ + (s0₂ + 1) ≤ r₁) := by omega
      have h3 : ¬(r₁ < r₂) := by omega
      simp [h1, h2, h3, add_zero_mod]
    · by_cases h2 : r₂ + (s0₂ + 1) ≤ r₁
      · have h3 : ¬(r₁ < r₂) := by omega
        simp [h1, h2, h3, A.zero_add, add_zero_mod]
      · have h3 : r₁ < r₂ := by omega
        simp [h1, h2, h3, A.zero_add]
  have hsplit_all :
      sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => innerTerm r₁ s0₁ r₂ s0₂)))) =
      A.add
        (sumMod A.toGradedMod n (fun r₁ =>
          sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
            sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
              sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termN r₁ s0₁ r₂ s0₂)))))
        (A.add
          (sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
              sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
                sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termL r₁ s0₁ r₂ s0₂)))))
          (sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
              sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
                sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termR r₁ s0₁ r₂ s0₂)))))) := by
    rw [← sumMod_add, ← sumMod_add]
    apply sumMod_congr
    intro r₁ _
    rw [← sumMod_add, ← sumMod_add]
    apply sumMod_congr
    intro s0₁ _
    exact hsplit_inner r₁ s0₁
  rw [hsplit_all]
  -- Show Nested sum = 0 by dgaToAInf_stasheff + IsMultilinear
  have hNested :
      sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termN r₁ s0₁ r₂ s0₂)))) = A.zero := by
    let padN (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
      if r₁ < n ∧ s0₁ < n - r₁ ∧ r₂ < n - s0₁ ∧ s0₂ < n - s0₁ - r₂ then termN r₁ s0₁ r₂ s0₂ else A.zero
    have hpad_L : sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termN r₁ s0₁ r₂ s0₂)))) =
        sumMod A.toGradedMod n (fun r₁ =>
          sumMod A.toGradedMod n (fun s0₁ =>
            sumMod A.toGradedMod n (fun r₂ =>
              sumMod A.toGradedMod n (fun s0₂ => padN r₁ s0₁ r₂ s0₂)))) := by
      symm
      apply sumMod_congr; intro r₁ hr₁
      rw [← sumMod_eq_of_le A.toGradedMod (Nat.sub_le n r₁) _ (fun s0₁ hs _ => by
        apply sumMod_zero; intro r₂ _; apply sumMod_zero; intro s0₂ _
        dsimp only [padN]; rw [if_neg (by omega)])]
      apply sumMod_congr; intro s0₁ hs0₁
      rw [← sumMod_eq_of_le A.toGradedMod (Nat.sub_le n s0₁) _ (fun r₂ hr₂ _ => by
        apply sumMod_zero; intro s0₂ _
        dsimp only [padN]; rw [if_neg (by omega)])]
      apply sumMod_congr; intro r₂ hr₂
      rw [← sumMod_eq_of_le A.toGradedMod (by omega : n - s0₁ - r₂ ≤ n) _ (fun s0₂ hs0₂ _ => by
        dsimp only [padN]; rw [if_neg (by omega)])]
      apply sumMod_congr; intro s0₂ hs0₂
      dsimp only [padN]; rw [if_pos ⟨hr₁, hs0₁, hr₂, hs0₂⟩]
    rw [hpad_L]
    -- Reorder (r₁, s0₁, r₂, s0₂) -> (r₂, s0₁, s0₂, r₁)
    have hswap1 : sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod n (fun s0₁ =>
          sumMod A.toGradedMod n (fun r₂ =>
            sumMod A.toGradedMod n (fun s0₂ => padN r₁ s0₁ r₂ s0₂)))) =
        sumMod A.toGradedMod n (fun r₂ =>
          sumMod A.toGradedMod n (fun s0₁ =>
            sumMod A.toGradedMod n (fun s0₂ =>
              sumMod A.toGradedMod n (fun r₁ => padN r₁ s0₁ r₂ s0₂)))) := by
      have h1 : sumMod A.toGradedMod n (fun r₁ =>
          sumMod A.toGradedMod n (fun s0₁ =>
            sumMod A.toGradedMod n (fun r₂ =>
              sumMod A.toGradedMod n (fun s0₂ => padN r₁ s0₁ r₂ s0₂)))) =
          sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod n (fun r₂ =>
              sumMod A.toGradedMod n (fun s0₁ =>
                sumMod A.toGradedMod n (fun s0₂ => padN r₁ s0₁ r₂ s0₂)))) := by
        apply sumMod_congr; intro r₁ _; exact sumMod_swap A.toGradedMod n n _
      rw [h1, sumMod_swap]
      apply sumMod_congr; intro r₂ _
      rw [sumMod_swap]
      apply sumMod_congr; intro s0₁ _
      exact sumMod_swap A.toGradedMod n n _
    rw [hswap1]
    apply sumMod_zero
    intro r₂ hr₂
    -- Shrink (s0₁, s0₂) to triangle s0₁ + s0₂ < n - r₂
    have htri1 : sumMod A.toGradedMod n (fun s0₁ =>
        sumMod A.toGradedMod n (fun s0₂ =>
          sumMod A.toGradedMod n (fun r₁ => padN r₁ s0₁ r₂ s0₂))) =
        sumMod A.toGradedMod (n - r₂) (fun s0₁ =>
          sumMod A.toGradedMod (n - r₂ - s0₁) (fun s0₂ =>
            sumMod A.toGradedMod n (fun r₁ => padN r₁ s0₁ r₂ s0₂))) := by
      symm
      rw [sumMod_eq_of_le A.toGradedMod (Nat.sub_le n r₂) _ (fun s0₁ hs0₁ _ => by
        apply sumMod_zero; intro s0₂ _; apply sumMod_zero; intro r₁ _
        simp [padN]; intro _ _ _ h; omega)]
      apply sumMod_congr; intro s0₁ hs0₁
      rw [sumMod_eq_of_le A.toGradedMod (by omega : n - r₂ - s0₁ ≤ n) _ (fun s0₂ hs0₂ _ => by
        apply sumMod_zero; intro r₁ _
        simp [padN]; intro _ _ _ h; omega)]
    rw [htri1, sumMod_triangle]
    apply sumMod_zero
    intro s_tot0 hs_tot0
    -- For fixed (r₂, s_tot0), shift r₁ to r₂ + r_in for r_in < s_tot0 + 1
    have hshift : sumMod A.toGradedMod (s_tot0 + 1) (fun s0₁ =>
        sumMod A.toGradedMod n (fun r₁ => padN r₁ s0₁ r₂ (s_tot0 - s0₁))) =
        sumMod A.toGradedMod (s_tot0 + 1) (fun r_in =>
          sumMod A.toGradedMod (s_tot0 + 1 - r_in) (fun s0₁ =>
            padN (r₂ + r_in) s0₁ r₂ (s_tot0 - s0₁))) := by
      have hA : sumMod A.toGradedMod (s_tot0 + 1) (fun s0₁ =>
          sumMod A.toGradedMod n (fun r₁ => padN r₁ s0₁ r₂ (s_tot0 - s0₁))) =
          sumMod A.toGradedMod (s_tot0 + 1) (fun s0₁ =>
            sumMod A.toGradedMod (s_tot0 + 1) (fun r_in =>
              padN (r₂ + r_in) s0₁ r₂ (s_tot0 - s0₁))) := by
        apply sumMod_congr; intro s0₁ hs0₁
        have hle : r₂ + (s_tot0 + 1) ≤ n := by omega
        rw [← sumMod_eq_of_le A.toGradedMod hle _ (fun r₁ hr1_ge _ => by
          simp [padN, termN]; intro _ _ _ _ _ h; omega)]
        have hzero : sumMod A.toGradedMod (r₂ + (s_tot0 + 1)) (fun r₁ => padN r₁ s0₁ r₂ (s_tot0 - s0₁)) =
            sumMod A.toGradedMod (r₂ + (s_tot0 + 1)) (fun r₁ =>
              if r₂ ≤ r₁ then padN (r₂ + (r₁ - r₂)) s0₁ r₂ (s_tot0 - s0₁) else A.zero) := by
          apply sumMod_congr; intro r₁ _
          by_cases hle2 : r₂ ≤ r₁
          · rw [if_pos hle2, Nat.add_sub_cancel' hle2]
          · rw [if_neg hle2]; dsimp only [padN, termN]
            split
            · rw [if_neg (by omega)]
            · rfl
        rw [hzero]
        exact sumMod_shift_zero A.toGradedMod r₂ (s_tot0 + 1) (fun r_in => padN (r₂ + r_in) s0₁ r₂ (s_tot0 - s0₁))
      rw [hA, sumMod_swap]
      apply sumMod_congr; intro r_in hr_in
      symm
      exact sumMod_eq_of_le A.toGradedMod (Nat.sub_le (s_tot0 + 1) r_in) _ (fun s0₁ hs0₁ _ => by
        dsimp only [padN, termN]; split
        · rw [if_neg (by omega)]
        · rfl)
    rw [hshift]
    -- Now rewrite each term via outer_mid and pull φ outside via multilinear_sumMod
    let outer_mid := (w.drop r₂).take (s_tot0 + 1)
    have houter_len : outer_mid.length = s_tot0 + 1 := by
      simp [outer_mid, List.length_take, List.length_drop]; omega
    have hterm_eq : ∀ r_in, r_in < s_tot0 + 1 → ∀ s0₁, s0₁ < s_tot0 + 1 - r_in →
        padN (r₂ + r_in) s0₁ r₂ (s_tot0 - s0₁) =
        φ (w.take r₂ ++ [A.smul (koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)))
          (dgaToAInf A (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
            outer_mid.drop (r_in + (s0₁ + 1))))] ++ w.drop (r₂ + (s_tot0 + 1))) := by
      intro r_in hr_in s0₁ hs0₁
      have hb1 : r₂ + r_in < n := by omega
      have hb2 : s0₁ < n - (r₂ + r_in) := by omega
      have hb3 : r₂ < n - s0₁ := by omega
      have hb4 : s_tot0 - s0₁ < n - s0₁ - r₂ := by omega
      have hcond1 : r₂ ≤ r₂ + r_in := by omega
      have hcond2 : r₂ + r_in < r₂ + (s_tot0 - s0₁ + 1) := by omega
      simp only [padN, hb1, hb2, hb3, hb4, and_self, ↓reduceIte, termN, hcond1, hcond2, innerTerm]
      let r₁ := r₂ + r_in
      let s0₂ := s_tot0 - s0₁
      let w' := w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))] ++ w.drop (r₁ + (s0₁ + 1))
      have hlen_t1 : (w.take r₁).length = r₁ := List.length_take_of_le (by omega)
      have hlen_t2 : (w.take r₂).length = r₂ := List.length_take_of_le (by omega)
      have hpfx1 : w.take r₁ = w.take r₂ ++ outer_mid.take r_in := by
        rw [show r₁ = r₂ + r_in from rfl, List.take_add]
        simp only [outer_mid, List.take_take, Nat.min_eq_left (by omega : r_in ≤ s_tot0 + 1)]
      have hpfx2 : w'.take r₂ = w.take r₂ := by
        simp only [w', List.append_assoc, List.take_append_of_le_length (by omega : r₂ ≤ (w.take r₁).length)]
        simp [List.take_take, Nat.min_eq_left (by omega : r₂ ≤ r₁)]
      have hmid1 : (w.drop r₁).take (s0₁ + 1) = (outer_mid.drop r_in).take (s0₁ + 1) := by
        simp [r₁, outer_mid, List.drop_take, List.drop_drop, List.take_take,
          Nat.min_eq_left (by omega : s0₁ + 1 ≤ s_tot0 + 1 - r_in), Nat.add_comm r₂ r_in]
      have hmid2 : (w'.drop r₂).take (s0₂ + 1) =
          outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
            outer_mid.drop (r_in + (s0₁ + 1)) := by
        have hdrop_w' : w'.drop r₂ = (w.take r₁).drop r₂ ++
            [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))] ++ w.drop (r₁ + (s0₁ + 1)) := by
          simp only [w', List.append_assoc, List.drop_append, hlen_t1]
          rw [show r₂ - r₁ = 0 by omega, List.drop_zero, Nat.zero_sub, List.drop_zero]
        have htake_drop : (w.take r₁).drop r₂ = outer_mid.take r_in := by
          rw [hpfx1, List.drop_append, hlen_t2, Nat.sub_self, List.drop_zero]
          have hnil : (w.take r₂).drop r₂ = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil, List.nil_append]
        rw [hdrop_w', htake_drop, hmid1]
        have hlen_prefix : (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))]).length = r_in + 1 := by
          simp [List.length_take, houter_len]; omega
        rw [List.take_append, hlen_prefix]
        have htake_all : (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))]).take (s0₂ + 1) =
            outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] :=
          List.take_of_length_le (by omega)
        rw [htake_all]
        congr 1
        simp only [outer_mid, List.drop_take, List.drop_drop, r₁]
        rw [show s0₂ + 1 - (r_in + 1) = s_tot0 + 1 - (r_in + (s0₁ + 1)) by omega,
          show r₂ + r_in + (s0₁ + 1) = r₂ + (r_in + (s0₁ + 1)) by omega]
      have hsfx2 : w'.drop (r₂ + (s0₂ + 1)) = w.drop (r₂ + (s_tot0 + 1)) := by
        have hlen_p1 : (w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))]).length = r₁ + 1 := by
          simp [hlen_t1]
        rw [show w' = (w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))]) ++ w.drop (r₁ + (s0₁ + 1)) from rfl,
          List.drop_append, hlen_p1]
        have hdrop0 : (w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))]).drop (r₂ + (s0₂ + 1)) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hdrop0, List.nil_append, List.drop_drop]
        congr 1; omega
      have hsign : koszulSign (shiftedDegSum A.toGradedMod (w.take r₁)) *
          koszulSign (shiftedDegSum A.toGradedMod (w'.take r₂)) =
          koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)) := by
        rw [hpfx1, hpfx2, shiftedDegSum_append, koszulSign_add,
          Int.mul_comm (koszulSign (shiftedDegSum A.toGradedMod (w.take r₂))),
          Int.mul_assoc, koszulSign_sq, Int.mul_one]
      rw [hsign, hpfx2, hmid2, hsfx2, ← hml.2.2]
    have hsum_eq : sumMod A.toGradedMod (s_tot0 + 1) (fun r_in =>
        sumMod A.toGradedMod (s_tot0 + 1 - r_in) (fun s0₁ =>
          padN (r₂ + r_in) s0₁ r₂ (s_tot0 - s0₁))) =
        φ (w.take r₂ ++ [stasheffSum A.toGradedMod (dgaToAInf A) outer_mid] ++ w.drop (r₂ + (s_tot0 + 1))) := by
      have h1 : sumMod A.toGradedMod (s_tot0 + 1) (fun r_in =>
          sumMod A.toGradedMod (s_tot0 + 1 - r_in) (fun s0₁ =>
            padN (r₂ + r_in) s0₁ r₂ (s_tot0 - s0₁))) =
          sumMod A.toGradedMod (s_tot0 + 1) (fun r_in =>
            sumMod A.toGradedMod (s_tot0 + 1 - r_in) (fun s0₁ =>
              φ (w.take r₂ ++ [A.smul (koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)))
                (dgaToAInf A (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
                  outer_mid.drop (r_in + (s0₁ + 1))))] ++ w.drop (r₂ + (s_tot0 + 1))))) := by
        apply sumMod_congr; intro r_in hr_in
        apply sumMod_congr; intro s0₁ hs0₁
        exact hterm_eq r_in hr_in s0₁ hs0₁
      rw [h1]
      have h2 : ∀ r_in, sumMod A.toGradedMod (s_tot0 + 1 - r_in) (fun s0₁ =>
          φ (w.take r₂ ++ [A.smul (koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)))
            (dgaToAInf A (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
              outer_mid.drop (r_in + (s0₁ + 1))))] ++ w.drop (r₂ + (s_tot0 + 1)))) =
          φ (w.take r₂ ++ [sumMod A.toGradedMod (s_tot0 + 1 - r_in) (fun s0₁ =>
            A.smul (koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)))
              (dgaToAInf A (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
                outer_mid.drop (r_in + (s0₁ + 1)))))] ++ w.drop (r₂ + (s_tot0 + 1))) := by
        intro r_in
        exact multilinear_sumMod A φ hml _ _ _ _
      have h2' : (sumMod A.toGradedMod (s_tot0 + 1) fun r_in =>
          sumMod A.toGradedMod (s_tot0 + 1 - r_in) fun s0₁ =>
            φ (w.take r₂ ++ [A.smul (koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)))
              (dgaToAInf A (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
                outer_mid.drop (r_in + (s0₁ + 1))))] ++ w.drop (r₂ + (s_tot0 + 1)))) =
          (sumMod A.toGradedMod (s_tot0 + 1) fun r_in =>
            φ (w.take r₂ ++ [sumMod A.toGradedMod (s_tot0 + 1 - r_in) fun s0₁ =>
              A.smul (koszulSign (shiftedDegSum A.toGradedMod (outer_mid.take r_in)))
                (dgaToAInf A (outer_mid.take r_in ++ [dgaToAInf A ((outer_mid.drop r_in).take (s0₁ + 1))] ++
                  outer_mid.drop (r_in + (s0₁ + 1))))] ++ w.drop (r₂ + (s_tot0 + 1)))) := by
        apply sumMod_congr; intro r_in _; exact h2 r_in
      rw [h2']
      rw [multilinear_sumMod A φ hml]
      congr 2; congr 1
      unfold stasheffSum
      rw [houter_len]
    rw [hsum_eq, dgaToAInf_stasheff, hml.1]
  -- And Left + Right = 0
  have hDisj : A.add
      (sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termL r₁ s0₁ r₂ s0₂)))))
      (sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termR r₁ s0₁ r₂ s0₂))))) = A.zero := by
    let padL (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
      if r₁ < n ∧ s0₁ < n - r₁ ∧ r₂ < n - s0₁ ∧ s0₂ < n - s0₁ - r₂ then termL r₁ s0₁ r₂ s0₂ else A.zero
    let padR (r₁ s0₁ r₂ s0₂ : Nat) : A.B :=
      if r₁ < n ∧ s0₁ < n - r₁ ∧ r₂ < n - s0₁ ∧ s0₂ < n - s0₁ - r₂ then termR r₁ s0₁ r₂ s0₂ else A.zero
    have hpad_L : sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termL r₁ s0₁ r₂ s0₂)))) =
        sumMod A.toGradedMod n (fun r₂ =>
          sumMod A.toGradedMod n (fun s0₂ =>
            sumMod A.toGradedMod n (fun s0₁ =>
              sumMod A.toGradedMod n (fun r₂' => padL (r₂' + s0₂) s0₁ r₂ s0₂)))) := by
      have h1 : sumMod A.toGradedMod n (fun r₁ =>
          sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
            sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
              sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termL r₁ s0₁ r₂ s0₂)))) =
          sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod n (fun s0₁ =>
              sumMod A.toGradedMod n (fun r₂ =>
                sumMod A.toGradedMod n (fun s0₂ => padL r₁ s0₁ r₂ s0₂)))) := by
        symm
        apply sumMod_congr; intro r₁ hr₁
        rw [← sumMod_eq_of_le A.toGradedMod (Nat.sub_le n r₁) _ (fun s0₁ hs _ => by
          apply sumMod_zero; intro r₂ _; apply sumMod_zero; intro s0₂ _
          dsimp only [padL]; rw [if_neg (by omega)])]
        apply sumMod_congr; intro s0₁ hs0₁
        rw [← sumMod_eq_of_le A.toGradedMod (Nat.sub_le n s0₁) _ (fun r₂ hr₂ _ => by
          apply sumMod_zero; intro s0₂ _
          dsimp only [padL]; rw [if_neg (by omega)])]
        apply sumMod_congr; intro r₂ hr₂
        rw [← sumMod_eq_of_le A.toGradedMod (by omega : n - s0₁ - r₂ ≤ n) _ (fun s0₂ hs0₂ _ => by
          dsimp only [padL]; rw [if_neg (by omega)])]
        apply sumMod_congr; intro s0₂ hs0₂
        dsimp only [padL]; rw [if_pos ⟨hr₁, hs0₁, hr₂, hs0₂⟩]
      rw [h1]
      -- Swap (r₁, s0₁, r₂, s0₂) -> (r₂, s0₂, s0₁, r₁)
      have h2 : sumMod A.toGradedMod n (fun r₁ =>
          sumMod A.toGradedMod n (fun s0₁ =>
            sumMod A.toGradedMod n (fun r₂ =>
              sumMod A.toGradedMod n (fun s0₂ => padL r₁ s0₁ r₂ s0₂)))) =
          sumMod A.toGradedMod n (fun r₂ =>
            sumMod A.toGradedMod n (fun s0₂ =>
              sumMod A.toGradedMod n (fun s0₁ =>
                sumMod A.toGradedMod n (fun r₁ => padL r₁ s0₁ r₂ s0₂)))) := by
        have ha : sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod n (fun s0₁ =>
              sumMod A.toGradedMod n (fun r₂ =>
                sumMod A.toGradedMod n (fun s0₂ => padL r₁ s0₁ r₂ s0₂)))) =
            sumMod A.toGradedMod n (fun r₁ =>
              sumMod A.toGradedMod n (fun r₂ =>
                sumMod A.toGradedMod n (fun s0₁ =>
                  sumMod A.toGradedMod n (fun s0₂ => padL r₁ s0₁ r₂ s0₂)))) := by
          apply sumMod_congr; intro r₁ _; exact sumMod_swap A.toGradedMod n n _
        rw [ha, sumMod_swap]
        apply sumMod_congr; intro r₂ _
        have hb : sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod n (fun s0₁ =>
              sumMod A.toGradedMod n (fun s0₂ => padL r₁ s0₁ r₂ s0₂))) =
            sumMod A.toGradedMod n (fun r₁ =>
              sumMod A.toGradedMod n (fun s0₂ =>
                sumMod A.toGradedMod n (fun s0₁ => padL r₁ s0₁ r₂ s0₂))) := by
          apply sumMod_congr; intro r₁ _; exact sumMod_swap A.toGradedMod n n _
        rw [hb, sumMod_swap]
        apply sumMod_congr; intro s0₂ _
        exact sumMod_swap A.toGradedMod n n _
      rw [h2]
      apply sumMod_congr; intro r₂ _
      apply sumMod_congr; intro s0₂ hs0₂
      apply sumMod_congr; intro s0₁ _
      have hsh : sumMod A.toGradedMod n (fun r₁ => padL r₁ s0₁ r₂ s0₂) =
          sumMod A.toGradedMod (s0₂ + (n - s0₂)) (fun r₁ =>
            if s0₂ ≤ r₁ then padL (s0₂ + (r₁ - s0₂)) s0₁ r₂ s0₂ else A.zero) := by
        rw [show s0₂ + (n - s0₂) = n by omega]
        apply sumMod_congr; intro r₁ _
        by_cases hle : s0₂ ≤ r₁
        · rw [if_pos hle, Nat.add_sub_cancel' hle]
        · rw [if_neg hle]; dsimp only [padL, termL]; split
          · rw [if_neg (by omega)]
          · rfl
      rw [hsh, sumMod_shift_zero A.toGradedMod s0₂ (n - s0₂) (fun r₂' => padL (s0₂ + r₂') s0₁ r₂ s0₂)]
      rw [sumMod_eq_of_le A.toGradedMod (Nat.sub_le n s0₂) _ (fun r₂' hr2' _ => by
        dsimp only [padL]; rw [if_neg (by omega)])]
      apply sumMod_congr; intro r₂' _
      rw [Nat.add_comm s0₂ r₂']
    have hpad_R : sumMod A.toGradedMod n (fun r₁ =>
        sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
          sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
            sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termR r₁ s0₁ r₂ s0₂)))) =
        sumMod A.toGradedMod n (fun r₂ =>
          sumMod A.toGradedMod n (fun s0₂ =>
            sumMod A.toGradedMod n (fun s0₁ =>
              sumMod A.toGradedMod n (fun r₂' => padR r₂ s0₂ r₂' s0₁)))) := by
      have h1 : sumMod A.toGradedMod n (fun r₁ =>
          sumMod A.toGradedMod (n - r₁) (fun s0₁ =>
            sumMod A.toGradedMod (n - s0₁) (fun r₂ =>
              sumMod A.toGradedMod (n - s0₁ - r₂) (fun s0₂ => termR r₁ s0₁ r₂ s0₂)))) =
          sumMod A.toGradedMod n (fun r₁ =>
            sumMod A.toGradedMod n (fun s0₁ =>
              sumMod A.toGradedMod n (fun r₂ =>
                sumMod A.toGradedMod n (fun s0₂ => padR r₁ s0₁ r₂ s0₂)))) := by
        symm
        apply sumMod_congr; intro r₁ hr₁
        rw [← sumMod_eq_of_le A.toGradedMod (Nat.sub_le n r₁) _ (fun s0₁ hs _ => by
          apply sumMod_zero; intro r₂ _; apply sumMod_zero; intro s0₂ _
          dsimp only [padR]; rw [if_neg (by omega)])]
        apply sumMod_congr; intro s0₁ hs0₁
        rw [← sumMod_eq_of_le A.toGradedMod (Nat.sub_le n s0₁) _ (fun r₂ hr₂ _ => by
          apply sumMod_zero; intro s0₂ _
          dsimp only [padR]; rw [if_neg (by omega)])]
        apply sumMod_congr; intro r₂ hr₂
        rw [← sumMod_eq_of_le A.toGradedMod (by omega : n - s0₁ - r₂ ≤ n) _ (fun s0₂ hs0₂ _ => by
          dsimp only [padR]; rw [if_neg (by omega)])]
        apply sumMod_congr; intro s0₂ hs0₂
        dsimp only [padR]; rw [if_pos ⟨hr₁, hs0₁, hr₂, hs0₂⟩]
      rw [h1]
      apply sumMod_congr; intro r₂ _
      apply sumMod_congr; intro s0₂ _
      exact sumMod_swap A.toGradedMod n n _
    rw [hpad_L, hpad_R, ← sumMod_add]
    apply sumMod_zero; intro r₂ _
    rw [← sumMod_add]
    apply sumMod_zero; intro s0₂ _
    rw [← sumMod_add]
    apply sumMod_zero; intro s0₁ _
    rw [← sumMod_add]
    apply sumMod_zero; intro r₂' _
    -- Prove pairwise cancellation: padL (r₂' + s0₂) s0₁ r₂ s0₂ + padR r₂ s0₂ r₂' s0₁ = A.zero
    by_cases hact : r₂ + (s0₂ + 1) ≤ r₂' + s0₂ ∧ r₂' + s0₂ < n ∧ s0₁ < n - (r₂' + s0₂)
    · have hbL : (r₂' + s0₂ < n ∧ s0₁ < n - (r₂' + s0₂) ∧ r₂ < n - s0₁ ∧ s0₂ < n - s0₁ - r₂) ∧
          r₂ + (s0₂ + 1) ≤ r₂' + s0₂ := by omega
      have hbR : (r₂ < n ∧ s0₂ < n - r₂ ∧ r₂' < n - s0₂ ∧ s0₁ < n - s0₂ - r₂') ∧
          r₂ < r₂' := by omega
      simp only [padL, hbL.1, ↓reduceIte, termL, hbL.2, padR, hbR.1, termR, hbR.2,
        and_true, innerTerm]
      let r₁ := r₂' + s0₂
      let u := w.take r₂
      let mL := (w.drop r₂).take (s0₂ + 1)
      let v := (w.drop (r₂ + (s0₂ + 1))).take (r₁ - (r₂ + (s0₂ + 1)))
      let mR := (w.drop r₁).take (s0₁ + 1)
      let z := w.drop (r₁ + (s0₁ + 1))
      have hmL_len : mL.length = s0₂ + 1 := by
        simp [mL, List.length_take, List.length_drop]; omega
      have hu_len : u.length = r₂ := List.length_take_of_le (by omega)
      have htake1 : (w.take r₁).length = r₁ := List.length_take_of_le (by omega)
      let wL' := w.take r₁ ++ [dgaToAInf A ((w.drop r₁).take (s0₁ + 1))] ++ w.drop (r₁ + (s0₁ + 1))
      let wR' := w.take r₂ ++ [dgaToAInf A ((w.drop r₂).take (s0₂ + 1))] ++ w.drop (r₂ + (s0₂ + 1))
      have hw_split1 : w.take r₁ = u ++ mL ++ v := by
        have h2 : w.take r₁ = w.take (r₂ + (s0₂ + 1)) ++ v := by
          rw [show r₁ = (r₂ + (s0₂ + 1)) + (r₁ - (r₂ + (s0₂ + 1))) by omega, List.take_add]
        have h3 : w.take (r₂ + (s0₂ + 1)) = u ++ mL := by
          simp only [u, mL, List.take_add]
        rw [h2, h3]
      have hwL'_pfx : wL'.take r₂ = u := by
        simp only [wL', List.append_assoc, List.take_append_of_le_length (by omega : r₂ ≤ (w.take r₁).length)]
        simp [u, List.take_take, Nat.min_eq_left (by omega : r₂ ≤ r₁)]
      have hwL'_mid : (wL'.drop r₂).take (s0₂ + 1) = mL := by
        have hd : wL'.drop r₂ = (w.take r₁).drop r₂ ++ [dgaToAInf A mR] ++ z := by
          simp only [wL', List.append_assoc, List.drop_append, htake1]
          rw [show r₂ - r₁ = 0 by omega, List.drop_zero, Nat.zero_sub, List.drop_zero]
        rw [hd, List.append_assoc, List.take_append_of_le_length (by simp [List.length_drop, htake1]; omega)]
        simp [mL, List.drop_take, List.take_take, Nat.min_eq_left (by omega : s0₂ + 1 ≤ r₁ - r₂)]
      have hwL'_sfx : wL'.drop (r₂ + (s0₂ + 1)) = v ++ [dgaToAInf A mR] ++ z := by
        simp only [wL', List.append_assoc, List.drop_append, htake1]
        rw [show r₂ + (s0₂ + 1) - r₁ = 0 by omega, List.drop_zero]
        simp [v, List.drop_take]; exact ⟨rfl, rfl⟩
      have hwR'_pfx : wR'.take r₂' = u ++ [dgaToAInf A mL] ++ v := by
        have hlen_um : (u ++ [dgaToAInf A mL]).length = r₂ + 1 := by simp [hu_len]
        have hsub_r : r₂' - (r₂ + 1) = r₁ - (r₂ + (s0₂ + 1)) := by omega
        rw [show wR' = (u ++ [dgaToAInf A mL]) ++ w.drop (r₂ + (s0₂ + 1)) from rfl,
          List.take_append, List.take_of_length_le (by omega), hlen_um, hsub_r]
      have hwR'_mid : (wR'.drop r₂').take (s0₁ + 1) = mR := by
        have hlen_um : (u ++ [dgaToAInf A mL]).length = r₂ + 1 := by simp [hu_len]
        have hdrop : wR'.drop r₂' = (w.drop (r₂ + (s0₂ + 1))).drop (r₂' - (r₂ + 1)) := by
          rw [show wR' = (u ++ [dgaToAInf A mL]) ++ w.drop (r₂ + (s0₂ + 1)) from rfl,
            List.drop_append, hlen_um]
          have hnil : (u ++ [dgaToAInf A mL]).drop r₂' = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil, List.nil_append]
        rw [hdrop, List.drop_drop]
        congr 2; omega
      have hwR'_sfx : wR'.drop (r₂' + (s0₁ + 1)) = z := by
        have hlen_um : (u ++ [dgaToAInf A mL]).length = r₂ + 1 := by simp [hu_len]
        rw [show wR' = (u ++ [dgaToAInf A mL]) ++ w.drop (r₂ + (s0₂ + 1)) from rfl,
          List.drop_append, hlen_um]
        have hnil : (u ++ [dgaToAInf A mL]).drop (r₂' + (s0₁ + 1)) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hnil, List.nil_append, List.drop_drop]
        congr 1; omega
      -- Now both words are identical!
      have hword_eq : wL'.take r₂ ++ [dgaToAInf A ((wL'.drop r₂).take (s0₂ + 1))] ++ wL'.drop (r₂ + (s0₂ + 1)) =
          u ++ [dgaToAInf A mL] ++ v ++ [dgaToAInf A mR] ++ z := by
        rw [hwL'_pfx, hwL'_mid, hwL'_sfx]
        simp [List.append_assoc]
      have hword_eqR : wR'.take r₂' ++ [dgaToAInf A ((wR'.drop r₂').take (s0₁ + 1))] ++ wR'.drop (r₂' + (s0₁ + 1)) =
          u ++ [dgaToAInf A mL] ++ v ++ [dgaToAInf A mR] ++ z := by
        rw [hwR'_pfx, hwR'_mid, hwR'_sfx]
      rw [hword_eq, hword_eqR]
      by_cases hs02 : s0₂ ≥ 2
      · have hmL_zero : dgaToAInf A mL = A.zero := by
          rcases hm : mL with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, as⟩⟩⟩ <;> simp_all [dgaToAInf]
        rw [hmL_zero]
        have hzero_phi : φ (u ++ [A.zero] ++ v ++ [dgaToAInf A mR] ++ z) = A.zero := by
          have := hml.1 u (v ++ [dgaToAInf A mR] ++ z)
          simpa [List.append_assoc] using this
        rw [hzero_phi, A.smul_zero, A.smul_zero, A.zero_add]
      · have hmL_len12 : mL.length = 1 ∨ mL.length = 2 := by omega
        have hdeg : A.deg (dgaToAInf A mL) - 1 = shiftedDegSum A.toGradedMod mL + 1 :=
          dgaToAInf_deg A mL hmL_len12
        have hcancel : ∀ a b : Int, koszulSign a * (koszulSign a * b) = b := fun a b => by
          rw [← Int.mul_assoc, koszulSign_sq, Int.one_mul]
        have hsignL : koszulSign (shiftedDegSum A.toGradedMod (w.take r₁)) *
            koszulSign (shiftedDegSum A.toGradedMod (wL'.take r₂)) =
            koszulSign (shiftedDegSum A.toGradedMod mL + shiftedDegSum A.toGradedMod v) := by
          rw [hw_split1, hwL'_pfx, shiftedDegSum_append, shiftedDegSum_append,
            koszulSign_add, koszulSign_add,
            Int.mul_assoc (koszulSign (shiftedDegSum A.toGradedMod u)),
            Int.mul_comm _ (koszulSign (shiftedDegSum A.toGradedMod u)),
            ← Int.mul_assoc, koszulSign_sq, Int.one_mul, ← koszulSign_add]
        have hsignR : koszulSign (shiftedDegSum A.toGradedMod (w.take r₂)) *
            koszulSign (shiftedDegSum A.toGradedMod (wR'.take r₂')) =
            -koszulSign (shiftedDegSum A.toGradedMod mL + shiftedDegSum A.toGradedMod v) := by
          rw [hwR'_pfx, show u = w.take r₂ from rfl, shiftedDegSum_append, shiftedDegSum_append,
            koszulSign_add, koszulSign_add, Int.mul_assoc (koszulSign _), hcancel]
          simp only [shiftedDegSum, Int.add_zero, hdeg]
          rw [← koszulSign_add, show shiftedDegSum A.toGradedMod mL + 1 + shiftedDegSum A.toGradedMod v =
            (shiftedDegSum A.toGradedMod mL + shiftedDegSum A.toGradedMod v) + 1 by omega,
            koszulSign_add_one]
        rw [hsignL, hsignR]
        exact add_smul_zero A.toGradedMod _ _ (by omega) _
    · have hnotL : ¬((r₂' + s0₂ < n ∧ s0₁ < n - (r₂' + s0₂) ∧ r₂ < n - s0₁ ∧ s0₂ < n - s0₁ - r₂) ∧
          r₂ + (s0₂ + 1) ≤ r₂' + s0₂) := by omega
      have hnotR : ¬((r₂ < n ∧ s0₂ < n - r₂ ∧ r₂' < n - s0₂ ∧ s0₁ < n - s0₂ - r₂') ∧
          r₂ < r₂') := by omega
      have hL0 : padL (r₂' + s0₂) s0₁ r₂ s0₂ = A.zero := by
        simp only [padL, termL]
        split <;> [split <;> [exfalso; rfl]; rfl]
        exact hnotL ⟨‹_›, ‹_›⟩
      have hR0 : padR r₂ s0₂ r₂' s0₁ = A.zero := by
        simp only [padR, termR]
        split <;> [split <;> [exfalso; rfl]; rfl]
        exact hnotR ⟨‹_›, ‹_›⟩
      rw [hL0, hR0, A.zero_add]
  rw [hNested, hDisj, A.zero_add]

end OMA.P_mo_214990

theorem OMA.solution : type_of% @OMA.S_mo_214990.main := by
  refine ⟨OMA.P_mo_214990.dgaToAInf_stasheff, ?_, ?_, OMA.P_mo_214990.evalWordSum_barDiffSqWord⟩
  · intro A x k xs
    refine ⟨A.d_one, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_214990.dgaToAInf, A.deg_one, OMA.S_mo_214990.koszulSign, A.one_smul, A.one_mul]
    · simp [OMA.S_mo_214990.dgaToAInf, A.mul_one]
    · intro hk hlen _
      rcases xs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, as⟩⟩⟩ <;> simp_all [OMA.S_mo_214990.dgaToAInf] <;> omega
  · intro α w
    exact ⟨OMA.P_mo_214990.deconcat_head w,
      OMA.P_mo_214990.deconcat_getLast w,
      OMA.P_mo_214990.mem_deconcat w,
      OMA.P_mo_214990.mem_deconcatPos w,
      OMA.P_mo_214990.deconcat_coassoc w⟩
