import OMAReductions.R_mo_406469_R1

namespace OMA_mo_406469_R1_H3

open OMA.S_mo_406469
open scoped BigOperators

private lemma displacement_injective : Function.Injective displacement := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [displacement] at h ⊢

private def extPos {r : ℕ} (p : Point) (u : Fin r → Fin 4) (s : ℕ) : Point :=
  p + position u s

private def extSeen {r : ℕ} (p : Point) (visited : Finset Point) (u : Fin r → Fin 4) (s : ℕ) :
    Finset Point :=
  visited ∪ (Finset.range s).image (fun i => extPos p u (i + 1))

private def ValidExt (r : ℕ) (p : Point) (visited : Finset Point) (u : Fin r → Fin 4) : Prop :=
  ∀ s : Fin r, extPos p u (s.val + 1) ∉ extSeen p visited u s.val

private def extWeight (kinetic : Bool) (p : Point) (visited : Finset Point) {r : ℕ}
    (u : Fin r → Fin 4) : ℚ :=
  ∏ s ∈ Finset.range r, stepWeight kinetic (options (extPos p u s) (extSeen p visited u s))

private def extMarbles (N t : ℕ) (p : Point) (marbles : Finset Point) {r : ℕ}
    (u : Fin r → Fin 4) : Finset Point :=
  marbles ∪ ((Finset.range r).filter (fun s => N ∣ t + s + 1)).image (fun s => extPos p u (s + 1))

private lemma position_zero {r : ℕ} (u : Fin r → Fin 4) : position u 0 = 0 := by
  simp [position]

private lemma position_cons_succ {r : ℕ} (j : Fin 4) (u : Fin r → Fin 4) (s : ℕ) :
    position (Fin.cons j u) (s + 1) = displacement j + position u s := by
  unfold position
  have hfilt : (Finset.univ.filter (fun k : Fin (r + 1) => k.val < s + 1)) =
      insert 0 ((Finset.univ.filter (fun k : Fin r => k.val < s)).map
        ⟨Fin.succ, Fin.succ_injective r⟩) := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp
    · simp
  rw [hfilt, Finset.sum_insert (by simp), Finset.sum_map]
  simp only [Fin.cons_zero, Function.Embedding.coeFn_mk, Fin.cons_succ]

private lemma extPos_cons_zero {r : ℕ} (p : Point) (j : Fin 4) (u : Fin r → Fin 4) :
    extPos p (Fin.cons j u) 0 = p := by
  simp [extPos, position_zero]

private lemma extPos_cons_succ {r : ℕ} (p : Point) (j : Fin 4) (u : Fin r → Fin 4) (s : ℕ) :
    extPos p (Fin.cons j u) (s + 1) = extPos (p + displacement j) u s := by
  simp only [extPos, position_cons_succ, add_assoc]

private lemma extSeen_cons_zero {r : ℕ} (p : Point) (visited : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) :
    extSeen p visited (Fin.cons j u) 0 = visited := by
  simp [extSeen]

private lemma extSeen_cons_succ {r : ℕ} (p : Point) (visited : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) (s : ℕ) :
    extSeen p visited (Fin.cons j u) (s + 1) =
      extSeen (p + displacement j) (insert (p + displacement j) visited) u s := by
  unfold extSeen
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr hx)
    · cases i with
      | zero =>
        left; left
        rw [extPos_cons_succ, extPos, position_zero, add_zero]
      | succ i' =>
        right
        refine ⟨i', by omega, ?_⟩
        rw [extPos_cons_succ]
  · rintro ((rfl | hx) | ⟨i, hi, rfl⟩)
    · right
      refine ⟨0, Nat.zero_lt_succ s, ?_⟩
      rw [extPos_cons_succ, extPos, position_zero, add_zero]
    · exact Or.inl hx
    · right
      refine ⟨i + 1, by omega, ?_⟩
      rw [extPos_cons_succ]

private lemma extMarbles_cons {r : ℕ} (N t : ℕ) (p : Point) (marbles : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) :
    extMarbles N t p marbles (Fin.cons j u) =
      extMarbles N (t + 1) (p + displacement j)
        (if N ∣ t + 1 then insert (p + displacement j) marbles else marbles) u := by
  unfold extMarbles
  ext x
  by_cases hdiv : N ∣ t + 1
  · simp only [if_pos hdiv, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (hx | ⟨s, ⟨hs, hd⟩, rfl⟩)
      · exact Or.inl (Or.inr hx)
      · cases s with
        | zero =>
          left; left
          rw [extPos_cons_succ, extPos, position_zero, add_zero]
        | succ i =>
          right
          refine ⟨i, ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩, ?_⟩
          rw [extPos_cons_succ]
    · rintro ((rfl | hx) | ⟨i, ⟨hi, hd⟩, rfl⟩)
      · right
        refine ⟨0, ⟨Nat.zero_lt_succ r, by simpa using hdiv⟩, ?_⟩
        rw [extPos_cons_succ, extPos, position_zero, add_zero]
      · exact Or.inl hx
      · right
        refine ⟨i + 1, ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩, ?_⟩
        rw [extPos_cons_succ]
  · simp only [if_neg hdiv, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (hx | ⟨s, ⟨hs, hd⟩, rfl⟩)
      · exact Or.inl hx
      · cases s with
        | zero => exfalso; exact hdiv (by simpa using hd)
        | succ i =>
          right
          refine ⟨i, ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩, ?_⟩
          rw [extPos_cons_succ]
    · rintro (hx | ⟨i, ⟨hi, hd⟩, rfl⟩)
      · exact Or.inl hx
      · right
        refine ⟨i + 1, ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd⟩, ?_⟩
        rw [extPos_cons_succ]

private lemma validExt_cons_iff {r : ℕ} (p : Point) (visited : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) :
    ValidExt (r + 1) p visited (Fin.cons j u) ↔
      p + displacement j ∈ options p visited ∧
        ValidExt r (p + displacement j) (insert (p + displacement j) visited) u := by
  unfold ValidExt
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0
      rw [Fin.val_zero, extSeen_cons_zero, extPos_cons_succ, extPos, position_zero, add_zero] at h0
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, h0⟩
    · intro s
      have hs := h s.succ
      rw [Fin.val_succ, extSeen_cons_succ, extPos_cons_succ] at hs
      exact hs
  · rintro ⟨hj, hu⟩ s
    refine Fin.cases ?_ (fun i => ?_) s
    · rw [Fin.val_zero, extSeen_cons_zero, extPos_cons_succ, extPos, position_zero, add_zero]
      exact (Finset.mem_sdiff.mp hj).2
    · rw [Fin.val_succ, extSeen_cons_succ, extPos_cons_succ]
      exact hu i

private lemma extWeight_cons {r : ℕ} (kinetic : Bool) (p : Point) (visited : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) :
    extWeight kinetic p visited (Fin.cons j u) =
      stepWeight kinetic (options p visited) *
        extWeight kinetic (p + displacement j) (insert (p + displacement j) visited) u := by
  unfold extWeight
  rw [Finset.prod_range_succ']
  rw [extPos_cons_zero, extSeen_cons_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [extPos_cons_succ, extSeen_cons_succ]

open Classical in
private lemma totals_snd_eq (N : ℕ) (kinetic : Bool) :
    ∀ (r t : ℕ) (p : Point) (visited marbles : Finset Point),
      (totals N kinetic r t p visited marbles).2 =
        ∑ u ∈ Finset.univ.filter (ValidExt r p visited),
          extWeight kinetic p visited u * (longestLine (extMarbles N t p marbles u) : ℚ) := by
  intro r
  induction r with
  | zero =>
    intro t p visited marbles
    simp only [totals]
    have hfilt : (Finset.univ.filter (ValidExt 0 p visited)) = {Fin.elim0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _ s; exact Fin.elim0 s
    rw [hfilt, Finset.sum_singleton]
    simp [extWeight, extMarbles]
  | succ r ih =>
    intro t p visited marbles
    simp only [totals, Prod.snd_sum]
    set next := options p visited
    have hopt_bij : next = (Finset.univ.filter (fun j : Fin 4 => p + displacement j ∉ visited)).image
        (fun j => p + displacement j) := by
      ext v
      simp only [next, options, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨j, rfl⟩, hv⟩; exact ⟨j, hv, rfl⟩
      · rintro ⟨j, hv, rfl⟩; exact ⟨⟨j, rfl⟩, hv⟩
    have hinj_disp : Function.Injective (fun j : Fin 4 => p + displacement j) :=
      fun a b h => displacement_injective (add_left_cancel h)
    rw [hopt_bij, Finset.sum_image (fun a _ b _ h => hinj_disp h)]
    have hstep : ∀ j ∈ Finset.univ.filter (fun j : Fin 4 => p + displacement j ∉ visited),
        stepWeight kinetic ((Finset.univ.filter (fun j : Fin 4 => p + displacement j ∉ visited)).image
          (fun j => p + displacement j)) *
          (totals N kinetic r (t + 1) (p + displacement j) (insert (p + displacement j) visited)
            (if N ∣ t + 1 then insert (p + displacement j) marbles else marbles)).2 =
        ∑ u ∈ Finset.univ.filter (ValidExt r (p + displacement j) (insert (p + displacement j) visited)),
          extWeight kinetic p visited (Fin.cons j u) *
            (longestLine (extMarbles N t p marbles (Fin.cons j u)) : ℚ) := by
      intro j _
      rw [← hopt_bij, ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [extWeight_cons, extMarbles_cons, mul_assoc]
    rw [Finset.sum_congr rfl hstep]
    symm
    have hbi : Finset.univ.filter (ValidExt (r + 1) p visited) =
        (Finset.univ.filter (fun j : Fin 4 => p + displacement j ∉ visited)).biUnion (fun j =>
          (Finset.univ.filter (ValidExt r (p + displacement j) (insert (p + displacement j) visited))).image
            (Fin.cons j)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro hu
        have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
        rw [← hcons, validExt_cons_iff] at hu
        exact ⟨u 0, (Finset.mem_sdiff.mp hu.1).2, Fin.tail u, hu.2, hcons⟩
      · rintro ⟨j, hj, u', hu', rfl⟩
        rw [validExt_cons_iff]
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hj⟩, hu'⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_image]
      intro u1 _ u2 _ h
      exact funext fun i => by simpa using congrFun h i.succ
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u2, _, h⟩
      have h0 : j2 = j1 := by simpa using congrFun h 0
      exact hne h0.symm

private lemma extPos_zero_eq {n : ℕ} (w : Fin n → Fin 4) (s : ℕ) :
    extPos (0, 0) w s = position w s := by
  simp [extPos]

private lemma extSeen_zero_eq {n : ℕ} (w : Fin n → Fin 4) (s : ℕ) :
    extSeen (0, 0) {(0, 0)} w s = seen w s := by
  unfold extSeen seen
  ext x
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, Nat.zero_lt_succ s, position_zero w⟩
    · exact ⟨i + 1, by omega, (extPos_zero_eq w (i + 1)).symm⟩
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => left; exact position_zero w
    | succ i => right; exact ⟨i, by omega, extPos_zero_eq w (i + 1)⟩

private lemma validExt_zero_iff_injective {n : ℕ} (w : Fin n → Fin 4) :
    ValidExt n (0, 0) {(0, 0)} w ↔ Function.Injective (fun t : Fin (n + 1) => position w t.val) := by
  constructor
  · intro h a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hb : b.val - 1 < n := by omega
      have hnot := h ⟨b.val - 1, hb⟩
      rw [extSeen_zero_eq, extPos_zero_eq] at hnot
      dsimp only at hnot
      have hsucc : b.val - 1 + 1 = b.val := by omega
      rw [hsucc] at hnot
      apply hnot
      exact Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr (by omega), hab⟩
    · have ha : a.val - 1 < n := by omega
      have hnot := h ⟨a.val - 1, ha⟩
      rw [extSeen_zero_eq, extPos_zero_eq] at hnot
      dsimp only at hnot
      have hsucc : a.val - 1 + 1 = a.val := by omega
      rw [hsucc] at hnot
      apply hnot
      exact Finset.mem_image.mpr ⟨b.val, Finset.mem_range.mpr (by omega), hab.symm⟩
  · intro hinj s hmem
    rw [extSeen_zero_eq, extPos_zero_eq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hpos⟩
    have hk_lt : k < s.val + 1 := Finset.mem_range.mp hk
    have hk' : k < n + 1 := by omega
    have hs' : s.val + 1 < n + 1 := by omega
    have heq := hinj (a₁ := ⟨k, hk'⟩) (a₂ := ⟨s.val + 1, hs'⟩) hpos
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega

private lemma extWeight_zero_eq {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4) :
    extWeight kinetic (0, 0) {(0, 0)} w = walkWeight kinetic w := by
  unfold extWeight walkWeight
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [extPos_zero_eq, extSeen_zero_eq]

private lemma extMarbles_zero_eq {N K : ℕ} (hN : 0 < N) (w : Fin (N * K) → Fin 4) :
    extMarbles N 0 (0, 0) ∅ w = marbleSet w N K := by
  unfold extMarbles marbleSet
  ext x
  simp only [Finset.empty_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range, zero_add]
  constructor
  · rintro ⟨s, ⟨hs, ⟨m, hm⟩⟩, rfl⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm
      · exact hpos
    have hm_le : m ≤ K := by
      have hle : N * m ≤ N * K := by omega
      exact Nat.le_of_mul_le_mul_left hle hN
    refine ⟨m - 1, by omega, ?_⟩
    rw [extPos_zero_eq]
    congr 1
    have h1 : (m - 1 + 1) * N = N * m := by
      rw [Nat.sub_add_cancel hm_pos, Nat.mul_comm]
    omega
  · rintro ⟨j, hj, rfl⟩
    have hpos : 0 < (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
    have hle : (j + 1) * N ≤ N * K := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left N (by omega)
    refine ⟨(j + 1) * N - 1, ⟨by omega, ⟨j + 1, by rw [Nat.sub_add_cancel hpos, Nat.mul_comm]⟩⟩, ?_⟩
    rw [extPos_zero_eq, Nat.sub_add_cancel hpos]

end OMA_mo_406469_R1_H3

theorem OMA.solution : OMA.R_mo_406469_R1.H3 := by
  intro N K hN _ kinetic
  classical
  dsimp only
  rw [OMA_mo_406469_R1_H3.totals_snd_eq]
  have hfilt : Finset.univ.filter (OMA_mo_406469_R1_H3.ValidExt (N * K) (0, 0) {(0, 0)}) =
      OMA.S_mo_406469.completedWalks (N * K) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.S_mo_406469.completedWalks]
    exact OMA_mo_406469_R1_H3.validExt_zero_iff_injective w
  rw [hfilt]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [OMA_mo_406469_R1_H3.extWeight_zero_eq, OMA_mo_406469_R1_H3.extMarbles_zero_eq hN]
