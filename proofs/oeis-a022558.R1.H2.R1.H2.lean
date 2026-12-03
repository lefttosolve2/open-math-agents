import OMAReductions.R_oeis_a022558_R1_H2_R1

/-!
Insert a minimum at the end, or insert the second-smallest value and exclude
permutations that begin with the minimum. Neither insertion creates one of
the two forbidden patterns. Removing an initial minimum shortens the
required increasing prefix by one.
-/

namespace PermIns

/-- Insert the value `v` at position `d` and relabel the remaining positions and values in order. -/
def insEquiv {n : ℕ} (d v : Fin (n + 1)) :
    Equiv.Perm (Fin n) ≃ {q : Equiv.Perm (Fin (n + 1)) // q d = v} :=
  calc
    Equiv.Perm (Fin n) ≃ (Fin n ≃ {x : Fin (n + 1) // x ≠ v}) :=
      (Equiv.refl _).equivCongr (finSuccAboveEquiv v)
    _ ≃ {e : Option (Fin n) ≃ Fin (n + 1) // e none = v} := (Equiv.optionSubtype v).symm
    _ ≃ _ := ((finSuccEquiv' d).symm.equivCongr (Equiv.refl _)).subtypeEquiv
      (fun e => by simp)

@[simp] theorem ins_at_other {n : ℕ} (d v : Fin (n + 1)) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (insEquiv d v p).val (d.succAbove i) = v.succAbove (p i) := by
  change ((Equiv.optionSubtype v).symm _).val ((finSuccEquiv' d) (d.succAbove i)) = _
  rw [finSuccEquiv'_succAbove, Equiv.optionSubtype_symm_apply_apply_some]
  rfl

end PermIns

namespace PermIns

def Avoids {n k : ℕ} (p : Equiv.Perm (Fin n)) (t : Fin k → ℕ) : Prop :=
  ¬ ∃ a : Fin k ↪o Fin n, ∀ i j, p (a i) < p (a j) ↔ t i < t j

def Good {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Avoids p ![2, 1, 4, 3] ∧ Avoids p ![4, 1, 5, 2, 6, 3]

private theorem avoids_insert_iff {n k : ℕ} (d v : Fin (n + 1))
    (p : Equiv.Perm (Fin n)) (t : Fin k → ℕ)
    (skip : ∀ a : Fin k ↪o Fin (n + 1),
      (∀ i j, (insEquiv d v p).val (a i) < (insEquiv d v p).val (a j) ↔ t i < t j) →
      ∀ i, a i ≠ d) :
    Avoids (insEquiv d v p).val t ↔ Avoids p t := by
  constructor
  · intro h
    rintro ⟨a, ha⟩
    apply h
    refine ⟨a.trans (Fin.succAboveOrderEmb d), fun i j => ?_⟩
    change (insEquiv d v p).val (d.succAbove (a i)) <
      (insEquiv d v p).val (d.succAbove (a j)) ↔ _
    rw [ins_at_other, ins_at_other, Fin.succAbove_lt_succAbove_iff]
    exact ha i j
  · intro h
    rintro ⟨a, ha⟩
    choose b hb using fun i => Fin.exists_succAbove_eq (skip a ha i)
    have hm : StrictMono b := by
      intro i j hij
      apply (Fin.strictMono_succAbove d).lt_iff_lt.mp
      simpa only [hb] using a.strictMono hij
    apply h
    refine ⟨OrderEmbedding.ofStrictMono b hm, fun i j => ?_⟩
    change p (b i) < p (b j) ↔ _
    have hij := ha i j
    rw [← hb i, ← hb j, ins_at_other, ins_at_other, Fin.succAbove_lt_succAbove_iff] at hij
    exact hij

private theorem avoids_append_iff {n k : ℕ} (v : Fin (n + 1)) (hv : v.val ≤ 1)
    (p : Equiv.Perm (Fin n)) (t : Fin (k + 1) → ℕ) (x y : Fin (k + 1))
    (hxy : t x < t y) (hyl : t y < t (Fin.last k)) :
    Avoids (insEquiv (Fin.last n) v p).val t ↔ Avoids p t := by
  apply avoids_insert_iff
  intro a ha i hi
  have hl : a (Fin.last k) = Fin.last n := by
    apply le_antisymm (Fin.le_last _)
    rw [← hi]
    exact a.monotone (Fin.le_last i)
  have h₁ := (ha x y).mpr hxy
  have h₂ := (ha y (Fin.last k)).mpr hyl
  rw [hl, (insEquiv (Fin.last n) v p).property] at h₂
  change ((insEquiv (Fin.last n) v p).val (a x)).val <
    ((insEquiv (Fin.last n) v p).val (a y)).val at h₁
  change ((insEquiv (Fin.last n) v p).val (a y)).val < v.val at h₂
  omega

private theorem avoids_prepend_zero_iff {n k : ℕ} (p : Equiv.Perm (Fin n))
    (t : Fin (k + 1) → ℕ) (x : Fin (k + 1)) (hx : t x < t 0) :
    Avoids (insEquiv 0 0 p).val t ↔ Avoids p t := by
  apply avoids_insert_iff
  intro a ha i hi
  have hz : a 0 = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    rw [← hi]
    exact a.monotone (Fin.zero_le i)
  have hx' := (ha x 0).mpr hx
  rw [hz, (insEquiv 0 0 p).property] at hx'
  exact (not_lt_of_ge (Fin.zero_le _)) hx'

theorem good_append_iff {n : ℕ} (v : Fin (n + 1)) (hv : v.val ≤ 1)
    (p : Equiv.Perm (Fin n)) : Good (insEquiv (Fin.last n) v p).val ↔ Good p :=
  and_congr
    (avoids_append_iff v hv p ![2, 1, 4, 3] 1 0 (by decide) (by decide))
    (avoids_append_iff v hv p ![4, 1, 5, 2, 6, 3] 1 3 (by decide) (by decide))

theorem good_prepend_zero_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Good (insEquiv 0 0 p).val ↔ Good p :=
  and_congr
    (avoids_prepend_zero_iff p ![2, 1, 4, 3] 1 (by decide))
    (avoids_prepend_zero_iff p ![4, 1, 5, 2, 6, 3] 1 (by decide))

end PermIns

namespace PermIns

/-- The first `w` entries exist and are strictly increasing. -/
def Inc {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) : Prop :=
  w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j

theorem inc_append_iff {n : ℕ} (v : Fin (n + 1)) (hv : v.val < n)
    (p : Equiv.Perm (Fin n)) (w : ℕ) :
    Inc (insEquiv (Fin.last n) v p).val w ↔ Inc p w := by
  let q := insEquiv (Fin.last n) v p
  have hcast (i : Fin n) : q.val i.castSucc = v.succAbove (p i) := by
    simpa only [Fin.succAbove_last] using ins_at_other (Fin.last n) v p i
  constructor
  · intro h
    constructor
    · by_contra! hn
      have hmono : StrictMono (fun i ↦ q.val i) := by
        intro i j hij
        exact h.2 i j hij (by have := j.isLt; omega)
      have hlast : v = Fin.last n := q.property.symm.trans hmono.apply_eq
      exact (Nat.ne_of_lt hv) (congrArg Fin.val hlast)
    · intro i j hij hjw
      have hlt := h.2 i.castSucc j.castSucc hij hjw
      change q.val i.castSucc < q.val j.castSucc at hlt
      rw [hcast, hcast] at hlt
      exact Fin.succAbove_lt_succAbove_iff.mp hlt
  · rintro ⟨hw, hp⟩
    refine ⟨by omega, ?_⟩
    intro i j hij hjw
    have hij' : i.val < j.val := hij
    let i' : Fin n := ⟨i.val, by omega⟩
    let j' : Fin n := ⟨j.val, by omega⟩
    change q.val i'.castSucc < q.val j'.castSucc
    rw [hcast, hcast, Fin.succAbove_lt_succAbove_iff]
    exact hp i' j' hij' hjw

theorem inc_prepend_zero_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) :
    Inc (insEquiv 0 0 p).val w ↔ Inc p (w - 1) := by
  let q := insEquiv 0 0 p
  have hsucc (i : Fin n) : q.val i.succ = (p i).succ := by
    simpa only [Fin.zero_succAbove] using ins_at_other 0 0 p i
  constructor
  · rintro ⟨hw, hq⟩
    refine ⟨by omega, ?_⟩
    intro i j hij hjw
    have hlt := hq i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (by
      change j.val + 1 < w
      omega)
    change q.val i.succ < q.val j.succ at hlt
    rw [hsucc, hsucc] at hlt
    exact Fin.succ_lt_succ_iff.mp hlt
  · rintro ⟨hw, hp⟩
    refine ⟨by omega, ?_⟩
    intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro hij
        exact (lt_irrefl _ hij).elim
      · intro _ _
        change q.val 0 < q.val j'.succ
        rw [q.property, hsucc]
        exact Fin.succ_pos _
    · intro j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro hij
        exact (Nat.not_lt_zero _ hij).elim
      · intro hij hjw
        change q.val i'.succ < q.val j'.succ
        rw [hsucc, hsucc, Fin.succ_lt_succ_iff]
        apply hp i' j' (Fin.succ_lt_succ_iff.mp hij)
        change j'.val + 1 < w at hjw
        omega

end PermIns

namespace PermIns

private noncomputable def count {α : Type*} (P : α → Prop) : ℤ := Nat.card {a // P a}

private lemma count_congr {α : Type*} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    count P = count Q := by
  unfold count
  exact_mod_cast Nat.card_congr (Equiv.subtypeEquivRight h)

private lemma count_split {α : Type*} [Finite α] (P R : α → Prop) :
    count P = count (fun a => P a ∧ R a) + count (fun a => P a ∧ ¬ R a) := by
  classical
  have he := Nat.card_congr (Equiv.sumCompl (fun t : Subtype P => R t.val))
  rw [Nat.card_sum] at he
  have h₁ := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P R)
  have h₂ := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun a => ¬ R a))
  unfold count
  exact_mod_cast (h₁ ▸ h₂ ▸ he.symm)

private lemma count_insert {n : ℕ} (d v : Fin (n+1))
    (P : Equiv.Perm (Fin n) → Prop) (Q : Equiv.Perm (Fin (n+1)) → Prop)
    (h : ∀ p, P p ↔ Q (insEquiv d v p).val) :
    count P = count (fun q => q d = v ∧ Q q) := by
  let e := (insEquiv d v).subtypeEquiv (q := fun q => Q q.val) h
  unfold count
  exact_mod_cast Nat.card_congr (e.trans (Equiv.subtypeSubtypeEquivSubtypeInter _ Q))

private def allowed {n : ℕ} (w : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  Good p ∧ Inc p w

private def slot {n : ℕ} (l w : ℕ) (p : Equiv.Perm (Fin (n+1))) : Prop :=
  Good p ∧ (∀ i : Fin (n+1), i.val = n → (p i).val = l) ∧
  (∀ i j : Fin (n+1), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
  (0 < l → ∀ i : Fin (n+1), i.val = 0 → (p i).val ≠ 0) ∧ Inc p w

private lemma slot_iff {n : ℕ} (v : Fin (n+1)) (hv : v.val ≤ 1)
    (w : ℕ) (q : Equiv.Perm (Fin (n+1))) :
    slot v.val w q ↔ q (Fin.last n) = v ∧ allowed w q ∧ (0 < v.val → q 0 ≠ 0) := by
  constructor
  · rintro ⟨hg, hl, _, hf, hi⟩
    refine ⟨Fin.ext (hl _ rfl), ⟨hg, hi⟩, ?_⟩
    intro hp hzero
    exact hf hp 0 rfl (congrArg Fin.val hzero)
  · rintro ⟨hl, ⟨hg, hi⟩, hf⟩
    refine ⟨hg, ?_, ?_, ?_, hi⟩
    · intro i h
      have he : i = Fin.last n := Fin.ext h
      simpa [he] using congrArg Fin.val hl
    · intro i j hij h₁ h₂
      have h : (q i).val = (q j).val := by omega
      exact (hij.ne (q.injective (Fin.ext h))).elim
    · intro hp i h hzero
      have e : i = 0 := Fin.ext h
      exact hf hp (Fin.ext (by simpa [e] using hzero))

private lemma count_slot_zero (m w : ℕ) (hm : 1 ≤ m) :
    count (slot (n := m) 0 w) = count (allowed (n := m) w) := by
  let d := Fin.last m
  let v : Fin (m+1) := 0
  have hin := count_insert d v (allowed w) (allowed w) (by
    intro p
    exact ((good_append_iff v (by simp [v]) p).and
      (inc_append_iff v (by change 0 < m; omega) p w)).symm)
  refine (count_congr (fun q => ?_)).trans hin.symm
  simpa [v, d] using slot_iff v (by simp [v]) w q

private lemma count_slot_one (m w : ℕ) (hm : 1 ≤ m) :
    count (slot (n := m+1) 1 w) =
      count (allowed (n := m+1) w) - count (allowed (n := m) (w-1)) := by
  let d := Fin.last (m+1)
  let v : Fin ((m+1)+1) := ⟨1, by omega⟩
  have hv : v ≠ 0 := fun h => by have e := congrArg Fin.val h; simp [v] at e
  have happ (p : Equiv.Perm (Fin (m+1))) :
      (insEquiv d v p).val 0 = 0 ↔ p 0 = 0 := by
    have z : d.succAbove (0 : Fin (m+1)) = 0 := by simp [d]
    rw [← z, ins_at_other]
    simpa [z] using (Fin.succAbove_eq_zero_iff (b := p 0) hv)
  let P := allowed (n := m+1) w
  let R := fun p : Equiv.Perm (Fin (m+1)) => p 0 = 0
  have hnew : count (slot (n := m+1) 1 w) = count (fun p => P p ∧ ¬ R p) := by
    have hin := count_insert d v (fun p => P p ∧ ¬ R p)
      (fun q => allowed w q ∧ q 0 ≠ 0) (by
        intro p
        exact (((good_append_iff v (by rfl) p).and
          (inc_append_iff v (by change 1 < m+1; omega) p w)).and (happ p).not).symm)
    refine (count_congr (fun q => ?_)).trans hin.symm
    simpa [v, d] using slot_iff v (by rfl) w q
  have hzero : count (fun p => P p ∧ R p) = count (allowed (n := m) (w-1)) := by
    have hin := count_insert (0 : Fin (m+1)) 0 (allowed (w-1)) (allowed w) (by
      intro p
      exact ((good_prepend_zero_iff p).and (inc_prepend_zero_iff p w)).symm)
    exact (count_congr (fun _ => and_comm)).trans hin.symm
  have hsplit := count_split P R
  rw [hnew, ← hzero]
  dsimp only [P] at hsplit ⊢
  omega

end PermIns

namespace PermIns

theorem counting_step : OMA.R_oeis_a022558_R1_H2_R1.H2 := by
  intro h u hh hu m w hm
  have hcard (n t : ℕ) : h n t = count (allowed (n := n) t) := by
    rw [hh n t]
    simp only [count, allowed, Good, Inc, and_assoc]
    rfl
  have ucard (l k t : ℕ) : u l k t = count (slot (n := l+k) l t) := by
    rw [hu l k t, show l + 1 + k = (l+k)+1 by omega]
    simp only [count, slot, Good, Inc, and_assoc]
    rfl
  rw [ucard 0 m w, ucard 1 m w, hcard m w, hcard (m+1) w, hcard m (w-1),
    Nat.zero_add, Nat.add_comm 1 m]
  exact ⟨count_slot_zero m w hm, count_slot_one m w hm⟩

end PermIns

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1.H2 := PermIns.counting_step
