import OMAStatements.S_oeis_a207168
import Mathlib

/-!
Proof of OEIS A207168 via a 28-state poset transfer matrix `M` satisfying `(M - 1) ^ 5 = 0`.
-/

section Proof_oeis_a207168

open Finset

/-! ### Bit-packing of 7-bit rows and characterization of `avoids` -/

private def encRow (r : Fin 7 → Fin 2) : Fin 128 :=
  ⟨(r 0).val + 2 * (r 1).val + 4 * (r 2).val + 8 * (r 3).val +
      16 * (r 4).val + 32 * (r 5).val + 64 * (r 6).val, by
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    have h2 := (r 2).isLt
    have h3 := (r 3).isLt
    have h4 := (r 4).isLt
    have h5 := (r 5).isLt
    have h6 := (r 6).isLt
    omega⟩

private def decRow (k : Fin 128) (j : Fin 7) : Fin 2 :=
  ⟨(k.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by omega)⟩

private lemma decRow_encRow (r : Fin 7 → Fin 2) : decRow (encRow r) = r := by
  funext j
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  have h5 := (r 5).isLt
  have h6 := (r 6).isLt
  fin_cases j <;> apply Fin.ext <;> dsimp [decRow, encRow] <;> norm_num <;> omega

private lemma encRow_decRow (k : Fin 128) : encRow (decRow k) = k := by
  apply Fin.ext
  have hk := k.isLt
  dsimp [encRow, decRow]
  norm_num
  omega

private def validTriple (a b c : ℕ) : Bool :=
  (a != 0 || b != 0 || c != 0) && (a != 1 || b != 0 || c != 1)

private lemma validTriple_eq_true_iff (a b c : ℕ) :
    validTriple a b c = true ↔ (a, b, c) ≠ (0, 0, 0) ∧ (a, b, c) ≠ (1, 0, 1) := by
  simp only [validTriple, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Prod.mk.injEq]
  tauto

private def validRow (r : Fin 7 → Fin 2) : Bool :=
  (List.finRange 5).all fun j =>
    validTriple (r ⟨j.val, by omega⟩).val (r ⟨j.val + 1, by omega⟩).val
      (r ⟨j.val + 2, by omega⟩).val

private lemma validRow_eq_true_iff (r : Fin 7 → Fin 2) :
    validRow r = true ↔ ∀ j : Fin 5,
      ((r ⟨j.val, by omega⟩).val, (r ⟨j.val + 1, by omega⟩).val,
          (r ⟨j.val + 2, by omega⟩).val) ≠ (0, 0, 0) ∧
        ((r ⟨j.val, by omega⟩).val, (r ⟨j.val + 1, by omega⟩).val,
          (r ⟨j.val + 2, by omega⟩).val) ≠ (1, 0, 1) := by
  simp [validRow, List.all_eq_true, validTriple_eq_true_iff]

private def vList : List (Fin 128) :=
  [18, 19, 25, 28, 30, 31, 36, 38, 39, 50, 51, 57, 60, 62, 63,
    73, 76, 78, 79, 100, 102, 103, 114, 115, 121, 124, 126, 127]

private def vIdx (u : Fin 28) : Fin 128 :=
  vList[u.val]'(by simp [vList])

private def row28 (u : Fin 28) : Fin 7 → Fin 2 :=
  decRow (vIdx u)

private lemma row28_valid_all :
    (List.finRange 28).all (fun u => validRow (row28 u)) = true := by
  decide

private lemma row28_valid : ∀ u : Fin 28, validRow (row28 u) = true :=
  fun u => (List.all_eq_true.mp row28_valid_all) u (List.mem_finRange u)

private lemma vIdx_inj_all :
    (List.finRange 28).all
      (fun u => (List.finRange 28).all fun v => !(vIdx u == vIdx v) || (u == v)) = true := by
  decide

private lemma vIdx_inj : Function.Injective vIdx := by
  intro u v huv
  have h := List.all_eq_true.mp
    ((List.all_eq_true.mp vIdx_inj_all) u (List.mem_finRange u)) v (List.mem_finRange v)
  simpa [huv] using h

private lemma row28_inj : Function.Injective row28 := by
  intro u v huv
  apply vIdx_inj
  rw [← encRow_decRow (vIdx u), ← encRow_decRow (vIdx v)]
  exact congrArg encRow huv

private lemma valid128_surj_all :
    (List.finRange 128).all
      (fun k => !validRow (decRow k) || (List.finRange 28).any fun u => vIdx u == k) = true := by
  decide

private lemma valid128_surj :
    ∀ k : Fin 128, validRow (decRow k) = true → ∃ u : Fin 28, vIdx u = k := by
  intro k hk
  have h := List.all_eq_true.mp valid128_surj_all k (List.mem_finRange k)
  simp only [hk, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    beq_iff_eq] at h
  exact h

private lemma row28_surj (r : Fin 7 → Fin 2) (hr : validRow r = true) :
    ∃ u : Fin 28, row28 u = r := by
  have hr' : validRow (decRow (encRow r)) = true := by simpa [decRow_encRow] using hr
  obtain ⟨u, hu⟩ := valid128_surj (encRow r) hr'
  exact ⟨u, by dsimp [row28]; rw [hu, decRow_encRow]⟩

private noncomputable def validEquiv : { r : Fin 7 → Fin 2 // validRow r = true } ≃ Fin 28 :=
  (Equiv.ofBijective (fun u => ⟨row28 u, row28_valid u⟩)
    ⟨fun _ _ h => row28_inj (congrArg Subtype.val h),
     fun ⟨r, hr⟩ => let ⟨u, hu⟩ := row28_surj r hr; ⟨u, Subtype.ext hu⟩⟩).symm

private def leRow (v u : Fin 7 → Fin 2) : Prop :=
  ∀ j : Fin 7, (v j).val ≤ (u j).val

private def le28 (v u : Fin 28) : Bool :=
  (List.finRange 7).all fun j => Nat.ble (row28 v j).val (row28 u j).val

private lemma le28_eq_true_iff (v u : Fin 28) :
    le28 v u = true ↔ leRow (row28 v) (row28 u) := by
  simp [le28, leRow, List.all_eq_true, Nat.ble_eq]

private lemma triple_avoid_iff (a b c : Fin 2) :
    ((a.val, b.val, c.val) ≠ (0, 0, 1) ∧ (a.val, b.val, c.val) ≠ (1, 0, 1)) ↔
      c.val ≤ b.val := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [ne_eq, Prod.mk.injEq]
  omega

private lemma get_eq_val {r : ℕ} (x : Fin r → Fin 7 → Fin 2) {i j : ℕ}
    (hi : i < r) (hj : j < 7) :
    OMA.S_oeis_a207168.get x i j = (x ⟨i, hi⟩ ⟨j, hj⟩).val :=
  dif_pos ⟨hi, hj⟩

private lemma avoids_one_iff (x : Fin 1 → Fin 7 → Fin 2) :
    OMA.S_oeis_a207168.avoids x = true ↔ validRow (x 0) = true := by
  simp only [OMA.S_oeis_a207168.avoids, decide_eq_true_eq, Nat.reduceSub, validRow_eq_true_iff]
  constructor
  · intro h j
    have h1 := h.1 0 (by omega) j.val (by omega)
    rw [get_eq_val x (by omega) (by omega), get_eq_val x (by omega) (by omega),
      get_eq_val x (by omega) (by omega)] at h1
    exact h1
  · intro h
    refine ⟨fun i hi j hj => ?_, fun i hi => by omega⟩
    have hi0 : i = 0 := by omega
    subst hi0
    have h1 := h ⟨j, hj⟩
    rw [get_eq_val x hi (by omega), get_eq_val x hi (by omega),
      get_eq_val x hi (by omega)]
    exact h1

private lemma avoids_add_two_iff (m : ℕ) (x : Fin (m + 2) → Fin 7 → Fin 2) :
    OMA.S_oeis_a207168.avoids x = true ↔
      (∀ i : Fin (m + 2), validRow (x i) = true) ∧
        ∀ i : Fin m, leRow (x i.succ.succ) (x i.castSucc.succ) := by
  simp only [OMA.S_oeis_a207168.avoids, decide_eq_true_eq, Nat.reduceSub, Nat.add_sub_cancel]
  constructor
  · rintro ⟨hh, hv⟩
    refine ⟨fun i => (validRow_eq_true_iff (x i)).mpr (fun j => ?_), fun i j => ?_⟩
    · have h1 := hh i.val i.isLt j.val (by omega)
      rw [get_eq_val x i.isLt (by omega), get_eq_val x i.isLt (by omega),
        get_eq_val x i.isLt (by omega)] at h1
      exact h1
    · have h1 := hv i.val i.isLt j.val j.isLt
      rw [get_eq_val x (by omega) j.isLt, get_eq_val x (by omega) j.isLt,
        get_eq_val x (by omega) j.isLt] at h1
      exact (triple_avoid_iff _ _ _).mp h1
  · rintro ⟨hh, hv⟩
    refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩
    · have h1 := (validRow_eq_true_iff (x ⟨i, hi⟩)).mp (hh ⟨i, hi⟩) ⟨j, hj⟩
      rw [get_eq_val x hi (by omega), get_eq_val x hi (by omega),
        get_eq_val x hi (by omega)]
      exact h1
    · have h1 := hv ⟨i, hi⟩ ⟨j, hj⟩
      rw [get_eq_val x (by omega) hj, get_eq_val x (by omega) hj,
        get_eq_val x (by omega) hj]
      exact (triple_avoid_iff _ _ _).mpr h1

private noncomputable def avoidsAddTwoEquiv (m : ℕ) :
    { x : Fin (m + 2) → Fin 7 → Fin 2 // OMA.S_oeis_a207168.avoids x = true } ≃
      Fin 28 × { f : Fin (m + 1) → Fin 28 //
        ∀ i : Fin m, le28 (f i.succ) (f i.castSucc) = true } where
  toFun x :=
    let hx := (avoids_add_two_iff m x.1).mp x.2
    (validEquiv ⟨x.1 0, hx.1 0⟩,
      ⟨fun k => validEquiv ⟨x.1 k.succ, hx.1 k.succ⟩, fun i => by
        rw [le28_eq_true_iff]
        have hsub : ∀ r hr, row28 (validEquiv ⟨r, hr⟩) = r := by
          intro r hr
          exact congrArg Subtype.val (validEquiv.symm_apply_apply ⟨r, hr⟩)
        simpa [hsub] using hx.2 i⟩)
  invFun p :=
    ⟨Fin.cons (row28 p.1) (fun k => row28 (p.2.1 k)),
      (avoids_add_two_iff m _).mpr ⟨fun i => by
        cases i using Fin.cases with
        | zero => simp [row28_valid]
        | succ k => simp [row28_valid],
        fun i => by
          simpa [Fin.cons_succ] using (le28_eq_true_iff _ _).mp (p.2.2 i)⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact congrArg Subtype.val (validEquiv.symm_apply_apply _)
    | succ k =>
      simp only [Fin.cons_succ]
      exact congrArg Subtype.val (validEquiv.symm_apply_apply _)
  right_inv p := by
    ext1
    · dsimp
      exact validEquiv.apply_symm_apply p.1
    · apply Subtype.ext
      ext1 k
      dsimp
      exact validEquiv.apply_symm_apply (p.2.1 k)

/-! ### Poset matrix `M`, path counting, and `(M - 1) ^ 5 = 0` -/

private def M : Matrix (Fin 28) (Fin 28) ℤ :=
  Matrix.of fun u v => if le28 v u then 1 else 0

private def initFin {m : ℕ} (f : Fin (m + 2) → Fin 28) : Fin (m + 1) → Fin 28 :=
  fun i => f ⟨i.val, by omega⟩

private def snocFin {m : ℕ} (g : Fin (m + 1) → Fin 28) (v : Fin 28) : Fin (m + 2) → Fin 28 :=
  fun i => if h : i.val < m + 1 then g ⟨i.val, h⟩ else v

private lemma pow_M_eq_card (m : ℕ) (u v : Fin 28) :
    (M ^ m) u v = (Fintype.card { f : Fin (m + 1) → Fin 28 //
      f 0 = u ∧ f (Fin.last m) = v ∧ ∀ i : Fin m, le28 (f i.succ) (f i.castSucc) = true } : ℤ) := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      rw [Matrix.one_apply_eq]
      have hcard : Fintype.card { f : Fin 1 → Fin 28 //
          f 0 = u ∧ f (Fin.last 0) = u ∧ ∀ i : Fin 0, le28 (f i.succ) (f i.castSucc) = true } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩, ?_⟩
        rintro ⟨f, hf0, _, _⟩
        apply Subtype.ext
        funext i
        rw [Fin.eq_zero i]
        exact hf0
      rw [hcard]
      rfl
    · rw [Matrix.one_apply_ne huv]
      have hcard : Fintype.card { f : Fin 1 → Fin 28 //
          f 0 = u ∧ f (Fin.last 0) = v ∧ ∀ i : Fin 0, le28 (f i.succ) (f i.castSucc) = true } = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨f, hf0, hfv, _⟩ => huv (hf0.symm.trans (by simpa [Fin.last] using hfv))⟩
      rw [hcard]
      rfl
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsplit : (∑ w : Fin 28, (M ^ m) u w * M w v) =
        ∑ w : { w : Fin 28 // le28 v w = true }, (M ^ m) u w.1 := by
      rw [← Finset.sum_subtype (univ.filter (fun w => le28 v w = true)) (by simp)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [M, Matrix.of_apply]
      split_ifs <;> ring
    rw [hsplit]
    have heq : { f : Fin (m + 2) → Fin 28 //
        f 0 = u ∧ f (Fin.last (m + 1)) = v ∧
          ∀ i : Fin (m + 1), le28 (f i.succ) (f i.castSucc) = true } ≃
        Σ w : { w : Fin 28 // le28 v w = true },
          { g : Fin (m + 1) → Fin 28 //
            g 0 = u ∧ g (Fin.last m) = w.1 ∧
              ∀ i : Fin m, le28 (g i.succ) (g i.castSucc) = true } :=
      { toFun := fun f =>
          let hw := f.2.2.2 (Fin.last m)
          have hw' : le28 v (f.1 (Fin.last m).castSucc) = true := by
            simpa [Fin.succ_last, f.2.2.1] using hw
          ⟨⟨f.1 (Fin.last m).castSucc, hw'⟩,
            ⟨initFin f.1, f.2.1, rfl, fun i => f.2.2.2 i.castSucc⟩⟩
        invFun := fun p =>
          ⟨snocFin p.2.1 v,
            by simpa [snocFin] using p.2.2.1,
            by simp [snocFin, Fin.last],
            fun i => by
              by_cases hi : i.val < m
              · simp [snocFin, show i.val + 1 < m + 1 by omega, show i.val < m + 1 by omega]
                exact p.2.2.2.2 ⟨i.val, hi⟩
              · have him : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
                subst him
                have h1 : snocFin p.2.1 v (Fin.last m).succ = v := by simp [snocFin]
                have h2 : snocFin p.2.1 v (Fin.last m).castSucc = p.1.1 := by
                  simpa [snocFin, Fin.last] using p.2.2.2.1
                rw [h1, h2]
                exact p.1.2⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          dsimp [snocFin, initFin]
          split_ifs with hi
          · rfl
          · have him : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [him, f.2.2.1]
        right_inv := fun ⟨p1, ⟨g, hg0, hgl, hgf⟩⟩ => by
          have hsnoc : snocFin g v (Fin.last m).castSucc = p1.1 := by
            simpa [snocFin, Fin.last] using hgl
          have h2 : initFin (snocFin g v) = g := by
            funext i
            simp [initFin, snocFin, i.isLt]
          have subtype_heq : ∀ {P Q : (Fin (m + 1) → Fin 28) → Prop}
              {a b : Fin (m + 1) → Fin 28} (ha : P a) (hb : Q b),
              P = Q → a = b → HEq (⟨a, ha⟩ : Subtype P) (⟨b, hb⟩ : Subtype Q) := by
            intro P Q a b ha hb hPQ hab
            subst hPQ
            subst hab
            rfl
          refine Sigma.ext (Subtype.ext hsnoc) ?_
          refine subtype_heq _ _ ?_ h2
          funext g'
          dsimp only
          rw [hsnoc] }
    rw [Fintype.card_congr heq, Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ih w.1

private lemma a_one_eq : OMA.S_oeis_a207168.a 1 = 28 := by
  simp only [OMA.S_oeis_a207168.a]
  have heq : { x : Fin 1 → Fin 7 → Fin 2 // OMA.S_oeis_a207168.avoids x = true } ≃ Fin 28 :=
    { toFun := fun x => validEquiv ⟨x.1 0, (avoids_one_iff x.1).mp x.2⟩
      invFun := fun u => ⟨fun _ => row28 u, (avoids_one_iff _).mpr (row28_valid u)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        rw [Fin.eq_zero i]
        exact congrArg Subtype.val (validEquiv.symm_apply_apply _)
      right_inv := fun u => by
        dsimp
        exact validEquiv.apply_symm_apply u }
  have hcard : ((Finset.univ : Finset (Fin 1 → Fin 7 → Fin 2)).filter
      (fun x => OMA.S_oeis_a207168.avoids x)).card =
      Fintype.card { x : Fin 1 → Fin 7 → Fin 2 // OMA.S_oeis_a207168.avoids x = true } := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr heq, Fintype.card_fin]
  norm_num

private lemma a_add_two_eq (m : ℕ) :
    OMA.S_oeis_a207168.a (m + 2) = 28 * ∑ u : Fin 28, ∑ v : Fin 28, (M ^ m) u v := by
  simp only [OMA.S_oeis_a207168.a]
  have hcard1 : ((Finset.univ : Finset (Fin (m + 2) → Fin 7 → Fin 2)).filter
      (fun x => OMA.S_oeis_a207168.avoids x)).card =
      Fintype.card { x : Fin (m + 2) → Fin 7 → Fin 2 // OMA.S_oeis_a207168.avoids x = true } := by
    rw [Fintype.card_subtype]
  have hcard2 : { f : Fin (m + 1) → Fin 28 //
        ∀ i : Fin m, le28 (f i.succ) (f i.castSucc) = true } ≃
      Σ p : Fin 28 × Fin 28, { f : Fin (m + 1) → Fin 28 //
        f 0 = p.1 ∧ f (Fin.last m) = p.2 ∧ ∀ i : Fin m, le28 (f i.succ) (f i.castSucc) = true } :=
    { toFun := fun f => ⟨(f.1 0, f.1 (Fin.last m)), ⟨f.1, rfl, rfl, f.2⟩⟩
      invFun := fun s => ⟨s.2.1, s.2.2.2.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun ⟨p, ⟨f, h0, hl, hf⟩⟩ => by
        obtain ⟨u, v⟩ := p
        dsimp at h0 hl
        cases h0
        cases hl
        rfl }
  rw [hcard1, Fintype.card_congr (avoidsAddTwoEquiv m), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_congr hcard2, Fintype.card_sigma, Fintype.sum_prod_type]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (pow_M_eq_card m u v).symm

private def rankList : List ℕ :=
  [0, 1, 0, 0, 1, 2, 0, 1, 2, 1, 2, 1, 1, 2, 3, 0, 0, 1, 2, 1, 2, 3, 2, 3, 2, 2, 3, 4]

private def rank28 (u : Fin 28) : ℕ :=
  rankList[u.val]'(by simp [rankList])

private lemma rank28_le_four_all :
    (List.finRange 28).all (fun u => Nat.ble (rank28 u) 4) = true := by
  decide

private lemma rank28_le_four : ∀ u : Fin 28, rank28 u ≤ 4 :=
  fun u => Nat.ble_eq.mp ((List.all_eq_true.mp rank28_le_four_all) u (List.mem_finRange u))

private lemma rank28_strictMono_all :
    (List.finRange 28).all (fun u => (List.finRange 28).all fun v =>
      (u == v) || !le28 v u || Nat.ble (rank28 v + 1) (rank28 u)) = true := by
  decide

private lemma rank28_strictMono :
    ∀ u v : Fin 28, u ≠ v → le28 v u = true → rank28 v + 1 ≤ rank28 u := by
  intro u v huv hle
  have h := List.all_eq_true.mp
    ((List.all_eq_true.mp rank28_strictMono_all) u (List.mem_finRange u)) v (List.mem_finRange v)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Nat.ble_eq] at h
  rcases h with (rfl | hle') | hrank
  · exact (huv rfl).elim
  · rw [hle] at hle'; cases hle'
  · exact hrank

private lemma M_sub_one_pow_rank_le (k : ℕ) :
    ∀ u v : Fin 28, ((M - 1) ^ k) u v ≠ 0 → rank28 v + k ≤ rank28 u := by
  induction k with
  | zero =>
    intro u v huv
    rw [pow_zero] at huv
    by_cases heq : u = v
    · subst heq; simp
    · exfalso; apply huv; exact Matrix.one_apply_ne heq
  | succ k ih =>
    intro u v huv
    rw [pow_succ, Matrix.mul_apply] at huv
    obtain ⟨w, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero huv
    have hw1 : ((M - 1) ^ k) u w ≠ 0 := left_ne_zero_of_mul hmul
    have hw2 : (M - 1) w v ≠ 0 := right_ne_zero_of_mul hmul
    have hrank1 := ih u w hw1
    have hneq : w ≠ v := by
      intro heq
      subst heq
      have hle_self : le28 w w = true := by simp [le28, Nat.ble_eq]
      apply hw2
      simp [M, hle_self]
    have hle : le28 v w = true := by
      by_contra hfalse
      apply hw2
      simp only [Matrix.sub_apply, M, Matrix.of_apply, Matrix.one_apply_ne hneq, sub_zero]
      rw [if_neg hfalse]
    have hrank2 := rank28_strictMono w v hneq hle
    omega

private lemma M_sub_one_pow_five : (M - 1) ^ 5 = 0 := by
  ext u v
  by_contra hne
  have h1 := M_sub_one_pow_rank_le 5 u v hne
  have h2 := rank28_le_four u
  omega

private lemma M_pow_five_rec (k : ℕ) :
    M ^ (k + 5) = 5 • M ^ (k + 4) - 10 • M ^ (k + 3) +
      10 • M ^ (k + 2) - 5 • M ^ (k + 1) + M ^ k := by
  have hpoly : (Polynomial.X - 1 : Polynomial ℤ) ^ 5 =
      Polynomial.X ^ 5 - 5 * Polynomial.X ^ 4 + 10 * Polynomial.X ^ 3 -
        10 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1 := by
    ring
  have heval := congrArg (Polynomial.aeval M) hpoly
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.aeval_X, M_sub_one_pow_five] at heval
  have h5 : M ^ 5 = 5 • M ^ 4 - 10 • M ^ 3 + 10 • M ^ 2 - 5 • M + 1 := by
    have hs : M ^ 5 = 5 * M ^ 4 - 10 * M ^ 3 + 10 * M ^ 2 - 5 * M + 1 := by
      calc
        M ^ 5 = (M ^ 5 - 5 * M ^ 4 + 10 * M ^ 3 - 10 * M ^ 2 + 5 * M - 1) +
            (5 * M ^ 4 - 10 * M ^ 3 + 10 * M ^ 2 - 5 * M + 1) := by abel
        _ = 5 * M ^ 4 - 10 * M ^ 3 + 10 * M ^ 2 - 5 * M + 1 := by rw [← heval, zero_add]
    simpa [nsmul_eq_mul] using hs
  calc
    M ^ (k + 5) = M ^ k * M ^ 5 := by rw [pow_add]
    _ = M ^ k * (5 • M ^ 4 - 10 • M ^ 3 + 10 • M ^ 2 - 5 • M + 1) := by rw [h5]
    _ = 5 • M ^ (k + 4) - 10 • M ^ (k + 3) + 10 • M ^ (k + 2) - 5 • M ^ (k + 1) + M ^ k := by
      simp only [mul_add, mul_sub, mul_smul_comm, mul_one, ← pow_add, ← pow_succ]

/-! ### Explicit small values `a 1 .. a 6` via 28-entry list propagation -/

private def v0L : List ℤ := List.replicate 28 1

private def stepL (l : List ℤ) : List ℤ :=
  (List.finRange 28).map fun u =>
    ((List.finRange 28).map fun v => if le28 v u then l.getD v.val 0 else 0).sum

private def c1L : List ℤ :=
  [1, 2, 1, 1, 3, 6, 1, 2, 3, 2, 4, 2, 3, 8, 15, 1, 1, 2, 4, 2, 4, 6, 3, 6, 4, 6, 15, 28]

private def c2L : List ℤ :=
  [1, 3, 1, 1, 5, 14, 1, 3, 6, 3, 9, 3, 5, 21, 54, 1, 1, 3, 8, 3, 9, 18, 6, 18, 8, 14, 54, 136]

private def c3L : List ℤ :=
  [1, 4, 1, 1, 7, 25, 1, 4, 10, 4, 16, 4, 7, 40, 130, 1, 1, 4, 13, 4, 16, 40, 10, 40, 13, 25, 130, 409]

private def c4L : List ℤ :=
  [1, 5, 1, 1, 9, 39, 1, 5, 15, 5, 25, 5, 9, 65, 255, 1, 1, 5, 19, 5, 25, 75, 15, 75, 19, 39, 255, 961]

private lemma step0_eq : stepL v0L = c1L := by decide
private lemma step1_eq : stepL c1L = c2L := by decide
private lemma step2_eq : stepL c2L = c3L := by decide
private lemma step3_eq : stepL c3L = c4L := by decide

private lemma sum_v0L : v0L.sum = 28 := by decide
private lemma sum_c1L : c1L.sum = 136 := by decide
private lemma sum_c2L : c2L.sum = 409 := by decide
private lemma sum_c3L : c3L.sum = 961 := by decide
private lemma sum_c4L : c4L.sum = 1936 := by decide

private lemma length_stepL (l : List ℤ) : (stepL l).length = 28 := by
  simp [stepL]

private lemma getD_stepL (l : List ℤ) (u : Fin 28) :
    (stepL l).getD u.val 0 = ∑ v : Fin 28, M u v * l.getD v.val 0 := by
  have hu : u.val < (stepL l).length := by rw [length_stepL]; exact u.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  simp only [stepL, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [M, Matrix.of_apply]
  split_ifs <;> ring

private lemma v0L_getD_all :
    (List.finRange 28).all (fun u => v0L.getD u.val 0 == 1) = true := by
  decide

private lemma getD_iter_stepL (m : ℕ) (u : Fin 28) :
    (stepL^[m] v0L).getD u.val 0 = ∑ v : Fin 28, (M ^ m) u v := by
  induction m generalizing u with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    have hv0 : v0L.getD u.val 0 = 1 :=
      beq_iff_eq.mp ((List.all_eq_true.mp v0L_getD_all) u (List.mem_finRange u))
    rw [hv0, Finset.sum_eq_single u (fun v _ hv => Matrix.one_apply_ne hv.symm)
      (fun h => (h (mem_univ _)).elim), Matrix.one_apply_eq]
  | succ m ih =>
    rw [Function.iterate_succ_apply', getD_stepL, pow_succ']
    simp_rw [ih, Finset.mul_sum]
    conv_rhs =>
      arg 2
      ext v
      rw [Matrix.mul_apply]
    rw [Finset.sum_comm]

private lemma sum_eq_sum_getD (l : List ℤ) (hl : l.length = 28) :
    l.sum = ∑ u : Fin 28, l.getD u.val 0 := by
  rw [Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 => ?_
  simp [List.getD_eq_getElem?_getD, hi1]

private lemma a_add_two_eq_sum_iter (m : ℕ) (hlen : (stepL^[m] v0L).length = 28) :
    OMA.S_oeis_a207168.a (m + 2) = 28 * (stepL^[m] v0L).sum := by
  rw [a_add_two_eq, sum_eq_sum_getD _ hlen]
  congr 1
  refine Finset.sum_congr rfl fun u _ => (getD_iter_stepL m u).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a207168.main := by
  have ha1 : OMA.S_oeis_a207168.a 1 = 28 := a_one_eq
  have ha2 : OMA.S_oeis_a207168.a 2 = 784 := by
    rw [a_add_two_eq_sum_iter 0 (by simp [v0L])]
    simp [sum_v0L]
  have ha3 : OMA.S_oeis_a207168.a 3 = 3808 := by
    rw [a_add_two_eq_sum_iter 1 (length_stepL _)]
    simp [step0_eq, sum_c1L]
  have ha4 : OMA.S_oeis_a207168.a 4 = 11452 := by
    rw [a_add_two_eq_sum_iter 2 (by rw [Function.iterate_succ_apply']; exact length_stepL _)]
    simp [step0_eq, step1_eq, sum_c2L]
  have ha5 : OMA.S_oeis_a207168.a 5 = 26908 := by
    rw [a_add_two_eq_sum_iter 3 (by rw [Function.iterate_succ_apply']; exact length_stepL _)]
    simp [step0_eq, step1_eq, step2_eq, sum_c3L]
  have ha6 : OMA.S_oeis_a207168.a 6 = 54208 := by
    rw [a_add_two_eq_sum_iter 4 (by rw [Function.iterate_succ_apply']; exact length_stepL _)]
    simp [step0_eq, step1_eq, step2_eq, step3_eq, sum_c4L]
  have hrec : ∀ n : ℕ, 6 ≤ n →
      (OMA.S_oeis_a207168.a n : ℚ) =
        5 * OMA.S_oeis_a207168.a (n - 1) - 10 * OMA.S_oeis_a207168.a (n - 2) +
          10 * OMA.S_oeis_a207168.a (n - 3) - 5 * OMA.S_oeis_a207168.a (n - 4) +
            OMA.S_oeis_a207168.a (n - 5) := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · norm_num [ha1, ha2, ha3, ha4, ha5, ha6]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      have hentry : ∀ u v : Fin 28, (M ^ (k + 5)) u v =
          5 * (M ^ (k + 4)) u v - 10 * (M ^ (k + 3)) u v +
            10 * (M ^ (k + 2)) u v - 5 * (M ^ (k + 1)) u v + (M ^ k) u v := by
        intro u v
        have hrecM := congrFun (congrFun (M_pow_five_rec k) u) v
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at hrecM
        simp only [nsmul_eq_mul, Nat.cast_ofNat] at hrecM
        exact hrecM
      have hM : ∑ u : Fin 28, ∑ v : Fin 28, (M ^ (k + 5)) u v =
          5 * ∑ u : Fin 28, ∑ v : Fin 28, (M ^ (k + 4)) u v -
            10 * ∑ u : Fin 28, ∑ v : Fin 28, (M ^ (k + 3)) u v +
            10 * ∑ u : Fin 28, ∑ v : Fin 28, (M ^ (k + 2)) u v -
            5 * ∑ u : Fin 28, ∑ v : Fin 28, (M ^ (k + 1)) u v +
            ∑ u : Fin 28, ∑ v : Fin 28, (M ^ k) u v := by
        simp only [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hint : OMA.S_oeis_a207168.a (k + 7) =
          5 * OMA.S_oeis_a207168.a (k + 6) - 10 * OMA.S_oeis_a207168.a (k + 5) +
            10 * OMA.S_oeis_a207168.a (k + 4) - 5 * OMA.S_oeis_a207168.a (k + 3) +
              OMA.S_oeis_a207168.a (k + 2) := by
        have hsum := congrArg (28 * ·) hM
        simp only [mul_add, mul_sub, mul_left_comm (28 : ℤ)] at hsum
        rw [← a_add_two_eq (k + 5), ← a_add_two_eq (k + 4), ← a_add_two_eq (k + 3),
          ← a_add_two_eq (k + 2), ← a_add_two_eq (k + 1), ← a_add_two_eq k] at hsum
        linarith
      simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
        show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
        show k + 7 - 5 = k + 2 by omega]
      exact_mod_cast hint
  refine ⟨?_, hrec⟩
  let S : PowerSeries ℚ :=
    PowerSeries.mk fun n => if n < 1 then 0 else (OMA.S_oeis_a207168.a n : ℚ)
  have hS_mul : S * ((1 - PowerSeries.X) ^ 5 : PowerSeries ℚ) =
      S - PowerSeries.C 5 * (PowerSeries.X ^ 1 * S) +
        PowerSeries.C 10 * (PowerSeries.X ^ 2 * S) -
        PowerSeries.C 10 * (PowerSeries.X ^ 3 * S) +
        PowerSeries.C 5 * (PowerSeries.X ^ 4 * S) -
        PowerSeries.X ^ 5 * S := by
    simp only [map_ofNat, pow_one]
    ring
  have hRHS : 28 * PowerSeries.X * (1 + 23 * PowerSeries.X + 6 * PowerSeries.X ^ 2 -
      PowerSeries.X ^ 3 + PowerSeries.X ^ 4) =
      (PowerSeries.C 28 * PowerSeries.X ^ 1 + PowerSeries.C 644 * PowerSeries.X ^ 2 +
        PowerSeries.C 168 * PowerSeries.X ^ 3 - PowerSeries.C 28 * PowerSeries.X ^ 4 +
        PowerSeries.C 28 * PowerSeries.X ^ 5 : PowerSeries ℚ) := by
    simp only [map_ofNat, pow_one]
    ring
  change S * ((1 - PowerSeries.X) ^ 5 : PowerSeries ℚ) = _
  rw [hS_mul, hRHS]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, S, PowerSeries.coeff_mk, mul_ite, mul_one, mul_zero]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | hn6
  · norm_num
  · norm_num [ha1]
  · norm_num [ha1, ha2]
  · norm_num [ha1, ha2, ha3]
  · norm_num [ha1, ha2, ha3, ha4]
  · norm_num [ha1, ha2, ha3, ha4, ha5]
  · have hr := hrec n hn6
    simp only [show ¬ n < 1 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega,
      show ¬ (n - 1 < 1) by omega, show ¬ (n - 2 < 1) by omega, show ¬ (n - 3 < 1) by omega,
      show ¬ (n - 4 < 1) by omega, show ¬ (n - 5 < 1) by omega, ↓reduceIte]
    split_ifs <;> try omega
    linear_combination hr

end Proof_oeis_a207168
