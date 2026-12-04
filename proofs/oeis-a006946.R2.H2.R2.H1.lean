import OMAReductions.R_oeis_a006946_R2_H2_R2

-- Step oeis-a006946.R2.H2.R2.H1: hypothesis H1 of reduction oeis-a006946.R2.H2.R2
-- Credit: @walterreade

open scoped BigOperators Classical
open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

namespace DeBruijnOddHalf

private abbrev Word (n : ℕ) := Fin n → Bool

private def rot {n : ℕ} (w : Word n) : Word n :=
  if h : 0 < n then fun i => w ⟨(i.val + 1) % n, Nat.mod_lt _ h⟩ else w

private def flip {n : ℕ} (w : Word n) : Word n :=
  fun i => !(w i)

private def wt {n : ℕ} (w : Word n) : ℕ :=
  ∑ i : Fin n, (w i).toNat

private def const0 (n : ℕ) : Word n := fun _ => false
private def const1 (n : ℕ) : Word n := fun _ => true

private lemma rot_apply {n : ℕ} (hn : 0 < n) (w : Word n) (i : Fin n) :
    rot w i = w ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  simp [rot, hn]

private lemma rot_iter_apply {n : ℕ} (hn : 0 < n) (w : Word n) (k : ℕ) (i : Fin n) :
    (rot^[k] w) i = w ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', rot_apply hn, ih]
    congr 1
    apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

private lemma rot_pow_n {n : ℕ} (hn : 0 < n) (w : Word n) : rot^[n] w = w := by
  funext i
  rw [rot_iter_apply hn]
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private lemma rot_shiftsTo {n : ℕ} (w : Word n) : shiftsTo w (rot w) := by
  intro i hi
  have hn : 0 < n := by omega
  rw [rot_apply hn]
  congr 1
  apply Fin.ext
  exact (Nat.mod_eq_of_lt hi).symm

private lemma flip_flip {n : ℕ} (w : Word n) : flip (flip w) = w := by
  funext i
  simp [flip]

private lemma flip_inj {n : ℕ} : Function.Injective (@flip n) :=
  Function.LeftInverse.injective flip_flip

private lemma flip_rot {n : ℕ} (w : Word n) : flip (rot w) = rot (flip w) := by
  by_cases hn : 0 < n
  · funext i
    simp [flip, rot_apply hn]
  · simp [rot, hn]

private lemma flip_rot_iter {n : ℕ} (k : ℕ) (w : Word n) :
    flip (rot^[k] w) = rot^[k] (flip w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', flip_rot, ih]

private lemma shiftsTo_flip {n : ℕ} {u v : Word n} :
    shiftsTo (flip u) (flip v) ↔ shiftsTo u v := by
  constructor
  · intro h i hi
    have := h i hi
    simpa [flip] using this
  · intro h i hi
    simpa [flip] using congrArg (!·) (h i hi)

private lemma isIndependent_image_flip {n : ℕ} {S : Finset (Word n)} (hS : isIndependent S) :
    isIndependent (S.image flip) := by
  intro u hu v hv ⟨hne, hadj⟩
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
  have hne' : u' ≠ v' := fun h => hne (h ▸ rfl)
  refine hS u' hu' v' hv' ⟨hne', ?_⟩
  rcases hadj with h | h
  · exact Or.inl (shiftsTo_flip.mp h)
  · exact Or.inr (shiftsTo_flip.mp h)

private lemma wt_flip {n : ℕ} (w : Word n) : wt w + wt (flip w) = n := by
  unfold wt flip
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n, (w i).toNat + (!(w i)).toNat = 1 := fun i => by cases w i <;> rfl
  simp [h1]

private lemma wt_rot {n : ℕ} (hn : 0 < n) (w : Word n) : wt (rot w) = wt w := by
  unfold wt
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp
        have hi := i.isLt
        by_cases h1 : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1]
          have : i.val + 1 + n - 1 = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self, zero_add]
          have : n - 1 < n := by omega
          rw [Nat.mod_eq_of_lt this]
          omega
      right_inv := fun i => by
        apply Fin.ext
        dsimp
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          have : n - 1 + 1 = n := by omega
          rw [this, Nat.mod_self]
        · have : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
          have : i.val - 1 + 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi] }
  calc ∑ i : Fin n, (rot w i).toNat
      = ∑ i : Fin n, (w (e i)).toNat := Finset.sum_congr rfl fun i _ => by rw [rot_apply hn]; rfl
    _ = ∑ i : Fin n, (w i).toNat := Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma wt_rot_iter {n : ℕ} (hn : 0 < n) (k : ℕ) (w : Word n) :
    wt (rot^[k] w) = wt w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', wt_rot hn, ih]

private lemma rot_iter_add {n : ℕ} (a b : ℕ) (w : Word n) :
    rot^[a + b] w = rot^[a] (rot^[b] w) := Function.iterate_add_apply rot a b w

private lemma rot_iter_mod {n : ℕ} (hn : 0 < n) (k : ℕ) (w : Word n) :
    rot^[k] w = rot^[k % n] w := by
  funext i
  rw [rot_iter_apply hn, rot_iter_apply hn]
  congr 1
  apply Fin.ext
  exact (Nat.add_mod_mod i.val k n).symm

/-! ## Section 1: Cyclic orbits and evenness of the half-cycle sum -/

private lemma exists_per {n : ℕ} (hn : 0 < n) (w : Word n) :
    ∃ k : ℕ, 0 < k ∧ rot^[k] w = w :=
  ⟨n, hn, rot_pow_n hn w⟩

private noncomputable def per {n : ℕ} (hn : 0 < n) (w : Word n) : ℕ :=
  Nat.find (exists_per hn w)

private lemma per_pos {n : ℕ} (hn : 0 < n) (w : Word n) : 0 < per hn w :=
  (Nat.find_spec (exists_per hn w)).1

private lemma rot_pow_per {n : ℕ} (hn : 0 < n) (w : Word n) :
    rot^[per hn w] w = w :=
  (Nat.find_spec (exists_per hn w)).2

private lemma per_le {n : ℕ} (hn : 0 < n) {w : Word n} {k : ℕ}
    (hk : 0 < k) (hrot : rot^[k] w = w) : per hn w ≤ k :=
  Nat.find_min' (exists_per hn w) ⟨hk, hrot⟩

private lemma rot_pow_eq_iff_per_dvd {n : ℕ} (hn : 0 < n) (w : Word n) (k : ℕ) :
    rot^[k] w = w ↔ per hn w ∣ k := by
  constructor
  · intro h
    by_contra hndvd
    have hpos : 0 < k % per hn w := Nat.pos_of_ne_zero fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hlt : k % per hn w < per hn w := Nat.mod_lt _ (per_pos hn w)
    have hdiv : rot^[per hn w * (k / per hn w)] w = w := by
      induction (k / per hn w) with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, rot_iter_add, ih, rot_pow_per hn w]
    have hrem : rot^[k % per hn w] w = w := by
      have hsplit : k % per hn w + per hn w * (k / per hn w) = k := by
        rw [add_comm]; exact Nat.div_add_mod k (per hn w)
      have := h
      rw [← hsplit, rot_iter_add, hdiv] at this
      exact this
    have := per_le hn hpos hrem
    omega
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, rot_iter_add, ih, rot_pow_per hn w]

private lemma per_dvd_n {n : ℕ} (hn : 0 < n) (w : Word n) : per hn w ∣ n :=
  (rot_pow_eq_iff_per_dvd hn w n).mp (rot_pow_n hn w)

private lemma rot_iter_eq_iff {n : ℕ} (hn : 0 < n) (w : Word n) {a b : ℕ}
    (ha : a < per hn w) (hb : b < per hn w) :
    rot^[a] w = rot^[b] w ↔ a = b := by
  constructor
  · intro h
    wlog hle : a ≤ b generalizing a b
    · exact (this hb ha h.symm (by omega)).symm
    have hdiff : rot^[b - a] w = w := by
      have h1 : rot^[n - a] (rot^[a] w) = w := by
        rw [← rot_iter_add, show n - a + a = n by have := Nat.le_of_dvd hn (per_dvd_n hn w); omega]
        exact rot_pow_n hn w
      have h2 := congrArg (rot^[n - a]) h
      rw [h1, ← rot_iter_add] at h2
      have hper : n - a + b = (b - a) + n := by
        have := Nat.le_of_dvd hn (per_dvd_n hn w); omega
      rw [hper, rot_iter_add, rot_pow_n hn w] at h2
      exact h2.symm
    have hdvd := (rot_pow_eq_iff_per_dvd hn w (b - a)).mp hdiff
    by_cases h0 : b - a = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
      omega
  · rintro rfl; rfl

private lemma per_eq_one_iff {n : ℕ} (hn : 0 < n) (w : Word n) :
    per hn w = 1 ↔ w = const0 n ∨ w = const1 n := by
  constructor
  · intro h1
    have hrot : rot w = w := by simpa [h1] using rot_pow_per hn w
    have hconst : ∀ i : Fin n, w i = w ⟨0, hn⟩ := by
      intro ⟨i, hi⟩
      induction i with
      | zero => rfl
      | succ i ih =>
        have hstep := congrFun hrot ⟨i, by omega⟩
        rw [rot_apply hn] at hstep
        have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod] at hstep
        exact hstep.trans (ih (by omega))
    cases h0 : w ⟨0, hn⟩
    · left; funext i; exact (hconst i).trans h0
    · right; funext i; exact (hconst i).trans h0
  · rintro (rfl | rfl)
    · exact Nat.le_antisymm (per_le hn (by decide) (by funext i; simp [const0, rot_apply hn])) (per_pos hn _)
    · exact Nat.le_antisymm (per_le hn (by decide) (by funext i; simp [const1, rot_apply hn])) (per_pos hn _)

private def orbit {n : ℕ} (w : Word n) : Finset (Word n) :=
  (Finset.range n).image (fun k => rot^[k] w)

private lemma mem_orbit_iff {n : ℕ} (hn : 0 < n) {u v : Word n} :
    v ∈ orbit u ↔ ∃ k : ℕ, rot^[k] u = v := by
  constructor
  · intro hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    exact (rot_iter_mod hn k u).symm

private lemma self_mem_orbit {n : ℕ} (hn : 0 < n) (w : Word n) : w ∈ orbit w :=
  (mem_orbit_iff hn).mpr ⟨0, rfl⟩

private lemma orbit_eq_of_mem {n : ℕ} (hn : 0 < n) {u v : Word n} (hv : v ∈ orbit u) :
    orbit v = orbit u := by
  obtain ⟨k, rfl⟩ := (mem_orbit_iff hn).mp hv
  ext x
  simp only [mem_orbit_iff hn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, rot_iter_add j k u⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j + (n - k % n), ?_⟩
    rw [rot_iter_mod hn k u, ← rot_iter_add, Nat.add_assoc,
      show n - k % n + k % n = n by have := Nat.mod_lt k hn; omega,
      rot_iter_add, rot_pow_n hn u]

private lemma orbit_eq_range_per {n : ℕ} (hn : 0 < n) (w : Word n) :
    orbit w = (Finset.range (per hn w)).image (fun k => rot^[k] w) := by
  ext v
  rw [mem_orbit_iff hn, Finset.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k % per hn w, Finset.mem_range.mpr (Nat.mod_lt _ (per_pos hn w)), ?_⟩
    have hdiv : rot^[per hn w * (k / per hn w)] w = w :=
      (rot_pow_eq_iff_per_dvd hn w _).mpr (dvd_mul_right _ _)
    have hsplit : k % per hn w + per hn w * (k / per hn w) = k := by
      rw [add_comm]; exact Nat.div_add_mod k (per hn w)
    conv_rhs => rw [← hsplit, rot_iter_add, hdiv]
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

private lemma card_orbit {n : ℕ} (hn : 0 < n) (w : Word n) :
    (orbit w).card = per hn w := by
  rw [orbit_eq_range_per hn w, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact (rot_iter_eq_iff hn w (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).mp hab

private lemma orbit_flip {n : ℕ} (w : Word n) :
    orbit (flip w) = (orbit w).image flip := by
  ext v
  simp only [orbit, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨rot^[k] w, ⟨k, hk, rfl⟩, flip_rot_iter k w⟩
  · rintro ⟨u, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (flip_rot_iter k w).symm⟩

private def Orbits (n : ℕ) : Finset (Finset (Word n)) :=
  Finset.univ.image orbit

private lemma orbits_pairwiseDisjoint {n : ℕ} (hn : 0 < n) :
    ((Orbits n : Set (Finset (Word n)))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
  exact hne ((orbit_eq_of_mem hn hw₁).symm.trans (orbit_eq_of_mem hn hw₂))

private lemma biUnion_orbits {n : ℕ} (hn : 0 < n) :
    (Orbits n).biUnion id = Finset.univ := by
  ext w
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨orbit w, Finset.mem_image_of_mem _ (Finset.mem_univ w), self_mem_orbit hn w⟩

private lemma card_eq_sum_orbits {n : ℕ} (hn : 0 < n) (T : Finset (Word n)) :
    T.card = ∑ C ∈ Orbits n, (T ∩ C).card := by
  have hdisj : ((Orbits n : Set (Finset (Word n)))).PairwiseDisjoint (fun C => T ∩ C) := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact (orbits_pairwiseDisjoint hn hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · intro hw
    exact ⟨orbit w, Finset.mem_image_of_mem _ (Finset.mem_univ w), hw, self_mem_orbit hn w⟩
  · rintro ⟨_, _, hw, _⟩
    exact hw

private lemma orbit_const0 {n : ℕ} (hn : 0 < n) : orbit (const0 n) = {const0 n} := by
  rw [orbit_eq_range_per hn, (per_eq_one_iff hn _).mpr (Or.inl rfl)]
  simp

private lemma orbit_const1 {n : ℕ} (hn : 0 < n) : orbit (const1 n) = {const1 n} := by
  rw [orbit_eq_range_per hn, (per_eq_one_iff hn _).mpr (Or.inr rfl)]
  simp

private lemma sum_half_orbits_even (h : ℕ) :
    Even (∑ C ∈ Orbits (2 * h + 1), (C.card - 1) / 2) := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  let lowO := (Orbits n).filter fun C => ∀ w ∈ C, wt w ≤ h
  let highO := (Orbits n).filter fun C => ∀ w ∈ C, h < wt w
  have hwt_const : ∀ C ∈ Orbits n, (∀ w ∈ C, wt w ≤ h) ∨ (∀ w ∈ C, h < wt w) := by
    intro C hC
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    by_cases hu : wt u ≤ h
    · left
      intro w hw
      obtain ⟨k, rfl⟩ := (mem_orbit_iff hn).mp hw
      rwa [wt_rot_iter hn]
    · right
      intro w hw
      obtain ⟨k, rfl⟩ := (mem_orbit_iff hn).mp hw
      rw [wt_rot_iter hn]
      omega
  have hunion : Orbits n = lowO ∪ highO := by
    ext C
    simp only [lowO, highO, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hC; rcases hwt_const C hC with h1 | h2
      · exact Or.inl ⟨hC, h1⟩
      · exact Or.inr ⟨hC, h2⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdisj : Disjoint lowO highO := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
    have hu1 := (Finset.mem_filter.mp h1).2 u (self_mem_orbit hn u)
    have hu2 := (Finset.mem_filter.mp h2).2 u (self_mem_orbit hn u)
    omega
  have himg : highO = lowO.image (fun C => C.image flip) := by
    ext C
    simp only [highO, lowO, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hC, hhigh⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
      refine ⟨orbit (flip u), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
      · intro w hw
        rw [orbit_flip] at hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have := wt_flip v
        have := hhigh v hv
        omega
      · rw [orbit_flip, Finset.image_image]
        have hff : (@flip n) ∘ (@flip n) = id := funext flip_flip
        simp [hff]
    · rintro ⟨D, ⟨hD, hlow⟩, rfl⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hD
      refine ⟨?_, ?_⟩
      · rw [← orbit_flip]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have := wt_flip v
        have := hlow v hv
        omega
  have hinj : Set.InjOn (fun C : Finset (Word n) => C.image flip) (lowO : Set (Finset (Word n))) := by
    intro C₁ _ C₂ _ heq
    have h1 := congrArg (fun S : Finset (Word n) => S.image flip) heq
    simp only [Finset.image_image] at h1
    have hff : (@flip n) ∘ (@flip n) = id := funext flip_flip
    simpa [hff] using h1
  rw [hunion, Finset.sum_union hdisj, himg, Finset.sum_image hinj]
  have hsame : ∀ C ∈ lowO, ((C.image flip).card - 1) / 2 = (C.card - 1) / 2 := by
    intro C _
    rw [Finset.card_image_of_injective C flip_inj]
  rw [Finset.sum_congr rfl hsame]
  exact ⟨∑ C ∈ lowO, (C.card - 1) / 2, rfl⟩

/-! ## Section 2: Sharp upper bound on `indepNum (2*h+1)` -/

private lemma cycle_indep_le {k : ℕ} (hk3 : 3 ≤ k) (hkodd : Odd k)
    (P : Fin k → Bool)
    (hind : ∀ i : Fin k, ¬ (P i = true ∧ P ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = true)) :
    (Finset.univ.filter fun i : Fin k => P i = true).card ≤ (k - 1) / 2 := by
  have hkpos : 0 < k := by omega
  let e : Fin k ≃ Fin k :=
    { toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hkpos⟩
      invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hkpos⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + k - 1 = i.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have : i.val + 1 = k := by omega
          rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
      right_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
            show k - 1 + 1 = k by omega, Nat.mod_self]
        · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < k), show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt i.isLt] }
  let c := (Finset.univ.filter fun i : Fin k => P i = true).card
  have hsum1 : ∑ i : Fin k, (if P i = true then 1 else 0) = c := by
    simp [c]
  have hsum2 : ∑ i : Fin k, (if P (e i) = true then 1 else 0) = c := by
    rw [Fintype.sum_equiv e _ (fun i => if P i = true then 1 else 0) (fun _ => rfl)]
    exact hsum1
  have hle : ∑ i : Fin k, ((if P i = true then 1 else 0) + (if P (e i) = true then 1 else 0)) ≤ k := by
    calc ∑ i : Fin k, ((if P i = true then 1 else 0) + (if P (e i) = true then 1 else 0))
        ≤ ∑ _i : Fin k, 1 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h1 : P i = true
          · by_cases h2 : P (e i) = true
            · exact (hind i ⟨h1, h2⟩).elim
            · simp [h1, h2]
          · by_cases h2 : P (e i) = true <;> simp [h1, h2]
      _ = k := by simp
  rw [Finset.sum_add_distrib, hsum1, hsum2] at hle
  obtain ⟨m, hm⟩ := hkodd
  omega

private lemma orbit_indep_le {h : ℕ} {T : Finset (Word (2 * h + 1))}
    (hT : isIndependent T) {w : Word (2 * h + 1)} (hw : w ≠ const0 (2 * h + 1))
    (hw1 : w ≠ const1 (2 * h + 1)) :
    (T ∩ orbit w).card ≤ ((orbit w).card - 1) / 2 := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  let k := per hn w
  have hk_dvd : k ∣ n := per_dvd_n hn w
  have hk_odd : Odd k := (Nat.odd_iff.mpr (by omega : n % 2 = 1)).of_dvd_nat hk_dvd
  have hk_ne1 : k ≠ 1 := by
    intro h1
    rcases (per_eq_one_iff hn w).mp h1 with rfl | rfl
    · exact hw rfl
    · exact hw1 rfl
  have hk3 : 3 ≤ k := by obtain ⟨m, hm⟩ := hk_odd; omega
  let P : Fin k → Bool := fun i => decide (rot^[i.val] w ∈ T)
  have hind : ∀ i : Fin k, ¬ (P i = true ∧ P ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = true) := by
    rintro i ⟨h1, h2⟩
    have hm1 : rot^[i.val] w ∈ T := of_decide_eq_true h1
    have hm2 : rot^[(i.val + 1) % k] w ∈ T := of_decide_eq_true h2
    have hstep : rot (rot^[i.val] w) = rot^[(i.val + 1) % k] w := by
      rw [← Function.iterate_succ_apply' rot i.val w]
      by_cases hlt : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.val + 1 = k := by omega
        change rot^[i.val + 1] w = rot^[(i.val + 1) % k] w
        rw [heq, Nat.mod_self]
        exact rot_pow_per hn w
    have hne : rot^[i.val] w ≠ rot^[(i.val + 1) % k] w := by
      intro heq
      have hidx := (rot_iter_eq_iff hn w i.isLt (Nat.mod_lt _ (by omega))).mp heq
      by_cases hlt : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have : i.val + 1 = k := by omega
        rw [this, Nat.mod_self] at hidx; omega
    exact hT _ hm1 _ hm2 ⟨hne, Or.inl (hstep ▸ rot_shiftsTo _)⟩
  have hcard_eq : (T ∩ orbit w).card = (Finset.univ.filter fun i : Fin k => P i = true).card := by
    apply Finset.card_bij (fun x _ => ⟨(Finset.mem_image.mp (by
      rw [← orbit_eq_range_per hn w]; exact (Finset.mem_inter.mp ‹_›).2)).choose,
      Finset.mem_range.mp (Finset.mem_image.mp (by
        rw [← orbit_eq_range_per hn w]; exact (Finset.mem_inter.mp ‹_›).2)).choose_spec.1⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq]
      have hspec := (Finset.mem_image.mp (by
        rw [← orbit_eq_range_per hn w]; exact (Finset.mem_inter.mp hx).2)).choose_spec
      rw [hspec.2]
      exact (Finset.mem_inter.mp hx).1
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_image.mp (by
        rw [← orbit_eq_range_per hn w]; exact (Finset.mem_inter.mp hx₁).2)).choose_spec.2
      have h2 := (Finset.mem_image.mp (by
        rw [← orbit_eq_range_per hn w]; exact (Finset.mem_inter.mp hx₂).2)).choose_spec.2
      have hval := congrArg Fin.val heq
      dsimp at hval
      rw [← h1, hval, h2]
    · intro i hi
      have hmemT : rot^[i.val] w ∈ T := of_decide_eq_true (Finset.mem_filter.mp hi).2
      have hmemO : rot^[i.val] w ∈ orbit w := (mem_orbit_iff hn).mpr ⟨i.val, rfl⟩
      refine ⟨rot^[i.val] w, Finset.mem_inter.mpr ⟨hmemT, hmemO⟩, ?_⟩
      apply Fin.ext
      dsimp
      have hspec := (Finset.mem_image.mp (by
        rw [← orbit_eq_range_per hn w]; exact hmemO)).choose_spec
      exact (rot_iter_eq_iff hn w (Finset.mem_range.mp hspec.1) i.isLt).mp hspec.2
  rw [hcard_eq, card_orbit hn w]
  exact cycle_indep_le hk3 hk_odd P hind

private lemma even_path_indep_le (b : ℕ) (P : ℕ → Bool)
    (hind : ∀ j < 2 * b - 1, ¬ (P j = true ∧ P (j + 1) = true)) :
    ((Finset.range (2 * b)).filter fun j => P j = true).card ≤ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hsplit : Finset.range (2 * (b + 1)) = Finset.range (2 * b) ∪ {2 * b, 2 * b + 1} := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hsplit, Finset.filter_union]
    have hle1 := Finset.card_union_le ((Finset.range (2 * b)).filter fun j => P j = true)
      (({2 * b, 2 * b + 1} : Finset ℕ).filter fun j => P j = true)
    have hih := ih (fun j hj => hind j (by omega))
    have hpair : (({2 * b, 2 * b + 1} : Finset ℕ).filter fun j => P j = true).card ≤ 1 := by
      have hnot := hind (2 * b) (by omega)
      by_cases h1 : P (2 * b) = true
      · have h2 : P (2 * b + 1) ≠ true := fun h => hnot ⟨h1, h⟩
        have : ({2 * b, 2 * b + 1} : Finset ℕ).filter (fun j => P j = true) = {2 * b} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hp⟩
            · rfl
            · exact (h2 hp).elim
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        rw [this]; simp
      · by_cases h2 : P (2 * b + 1) = true
        · have : ({2 * b, 2 * b + 1} : Finset ℕ).filter (fun j => P j = true) = {2 * b + 1} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hp⟩
              · exact (h1 hp).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, h2⟩
          rw [this]; simp
        · have : ({2 * b, 2 * b + 1} : Finset ℕ).filter (fun j => P j = true) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hp⟩ <;> [exact h1 hp; exact h2 hp]
          rw [this]; simp
    omega

private lemma odd_path_indep_le_and_force (a : ℕ) (P : ℕ → Bool)
    (hind : ∀ j < 2 * a, ¬ (P j = true ∧ P (j + 1) = true)) :
    ((Finset.range (2 * a + 1)).filter fun j => P j = true).card ≤ a + 1 ∧
    (((Finset.range (2 * a + 1)).filter fun j => P j = true).card = a + 1 →
      P 0 = true ∧ P (2 * a) = true) := by
  induction a with
  | zero =>
    constructor
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · intro hcard
      have hcard1 : ((Finset.range 1).filter fun j => P j = true).card = 1 := by simpa using hcard
      have hne : ((Finset.range 1).filter fun j => P j = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      obtain ⟨hjr, hjp⟩ := Finset.mem_filter.mp hj
      have : j = 0 := by simp at hjr; exact hjr
      subst this
      exact ⟨hjp, hjp⟩
  | succ a ih =>
    have hsplit : Finset.range (2 * (a + 1) + 1) = Finset.range (2 * a + 1) ∪ {2 * a + 1, 2 * a + 2} := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.range (2 * a + 1)) {2 * a + 1, 2 * a + 2} := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj2
      omega
    have hcard_split : ((Finset.range (2 * (a + 1) + 1)).filter fun j => P j = true).card =
        ((Finset.range (2 * a + 1)).filter fun j => P j = true).card +
        (({2 * a + 1, 2 * a + 2} : Finset ℕ).filter fun j => P j = true).card := by
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    obtain ⟨ih_le, ih_eq⟩ := ih (fun j hj => hind j (by omega))
    have hpair : (({2 * a + 1, 2 * a + 2} : Finset ℕ).filter fun j => P j = true).card ≤ 1 := by
      have hnot := hind (2 * a + 1) (by omega)
      by_cases h1 : P (2 * a + 1) = true
      · have h2 : P (2 * a + 2) ≠ true := fun h => hnot ⟨h1, h⟩
        have : ({2 * a + 1, 2 * a + 2} : Finset ℕ).filter (fun j => P j = true) = {2 * a + 1} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hp⟩
            · rfl
            · exact (h2 hp).elim
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        rw [this]; simp
      · by_cases h2 : P (2 * a + 2) = true
        · have : ({2 * a + 1, 2 * a + 2} : Finset ℕ).filter (fun j => P j = true) = {2 * a + 2} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hp⟩
              · exact (h1 hp).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, h2⟩
          rw [this]; simp
        · have : ({2 * a + 1, 2 * a + 2} : Finset ℕ).filter (fun j => P j = true) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hp⟩ <;> [exact h1 hp; exact h2 hp]
          rw [this]; simp
    refine ⟨by omega, fun heq => ?_⟩
    have hprev : ((Finset.range (2 * a + 1)).filter fun j => P j = true).card = a + 1 := by omega
    have hpair1 : (({2 * a + 1, 2 * a + 2} : Finset ℕ).filter fun j => P j = true).card = 1 := by omega
    obtain ⟨h0, h2a⟩ := ih_eq hprev
    have h2a1 : P (2 * a + 1) ≠ true := fun h => hind (2 * a) (by omega) ⟨h2a, h⟩
    have hne : (({2 * a + 1, 2 * a + 2} : Finset ℕ).filter fun j => P j = true).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hjm, hjp⟩ := Finset.mem_filter.mp hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjm
    rcases hjm with rfl | rfl
    · exact (h2a1 hjp).elim
    · exact ⟨h0, hjp⟩

private def chainL (h k : ℕ) : Word (2 * h + 1) :=
  fun i => decide (2 * h + 1 - 2 * k ≤ i.val ∧ (i.val - (2 * h + 1 - 2 * k)) % 2 = 0)

private def chainR (h k : ℕ) : Word (2 * h + 1) :=
  fun i => decide (i.val < 2 * k ∧ i.val % 2 = 1)

private lemma chainL_zero (h : ℕ) : chainL h 0 = const0 (2 * h + 1) := by
  funext i
  simp only [chainL, const0, Nat.mul_zero, Nat.sub_zero, decide_eq_false_iff_not, not_and]
  intro hle
  omega

private lemma chainR_zero (h : ℕ) : chainR h 0 = const0 (2 * h + 1) := by
  funext i
  simp [chainR, const0]

private lemma chainL_per_eq_n {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) :
    per (show 0 < 2 * h + 1 by omega) (chainL h k) = 2 * h + 1 := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  let w := chainL h k
  have hzeroPair : ∀ i : Fin n,
      (w i = false ∧ w ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = false) ↔
        (i.val + 1) % n < n - 2 * k := by
    intro i
    simp only [w, chainL, decide_eq_false_iff_not, not_and]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self]
      constructor
      · intro _; omega
      · intro _
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · omega
        · omega
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hge
        by_cases h1lt : i.val < n - 2 * k
        · have hsub : i.val + 1 - (2 * h + 1 - 2 * k) = 0 := by omega
          exact h2 (by omega) (by rw [hsub])
        · have hge1 : n - 2 * k ≤ i.val := by omega
          have hodd1 := h1 hge1
          have hodd2 := h2 (by omega)
          omega
      · intro hlt
        exact ⟨fun h1 => by omega, fun h2 => by omega⟩
  apply Nat.le_antisymm (Nat.le_of_dvd hn (per_dvd_n hn w))
  by_contra hlt
  let p := per hn w
  have hp_pos : 0 < p := per_pos hn w
  have hp_lt : p < n := by omega
  have hrot : rot^[p] w = w := rot_pow_per hn w
  have hinv : ∀ i : Fin n, ((i.val + p + 1) % n < n - 2 * k) ↔ ((i.val + 1) % n < n - 2 * k) := by
    intro i
    have h1 := hzeroPair i
    have h2 := hzeroPair ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩
    have heq1 : w ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩ = w i := by
      rw [← rot_iter_apply hn w p i, hrot]
    have heq2 : w ⟨(((i.val + p) % n) + 1) % n, Nat.mod_lt _ hn⟩ =
        w ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      have hm : (((i.val + p) % n) + 1) % n = (((i.val + 1) % n) + p) % n := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      have h3 : w ⟨(((i.val + 1) % n) + p) % n, Nat.mod_lt _ hn⟩ =
          w ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
        rw [← rot_iter_apply hn w p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩, hrot]
      simpa only [hm] using h3
    rw [← h1, ← heq1, ← heq2, h2]
    simp only [Nat.mod_add_mod]
  -- Count elements of `Fin n` in the periodic subset `{j | j < m}`; actually simpler:
  -- if `j < m` implies `(j + p) % n < m`, starting from `j = 0`, walking by `p` steps must stay `< m`!
  -- Specifically, take `j = m - 1` (since `1 ≤ m = n - 2k < n`): then `(m - 1 + p) % n < m`!
  -- Wait: if `p < n`, then `m - 1 + p` is either `< n` (so `m - 1 + p < m`, impossible since `p ≥ 1`!)
  -- or `≥ n` (so `m - 1 + p - n < m`, wait that CAN hold if `p > n - m`!).
  -- Better: use `p ∣ n`! Since `p ∣ n`, every residue mod `p` has the same number of elements in `{0, ..., m-1}`!
  -- Wait: `{0, ..., m-1}` has cardinality `m = n - 2k`, and is invariant under `+p mod n`!
  -- Since `+p mod n` has orbits all of size `n / p`, `(n / p) ∣ m`!
  -- Wait: if `q = n / p`, then `q ∣ n` and `q ∣ m = n - 2k`! Wait: `q` could divide `2k` (e.g. `n=9, k=3, m=3, q=3`)!
  -- No! Even simpler: in `ZMod n`, a nonempty proper interval `[0, m-1]` is NEVER invariant under `+p` for ANY `0 < p < n`!
  -- Proof: if `j = 0 ∈ [0, m-1]` and `m - 1 ∈ [0, m-1]`:
  -- Consider `a = (m - 1 + p) % n`. Since `p < n` and `m ≤ n - 2`:
  -- Wait: if `p ≤ n - m`, then `m ≤ m - 1 + p < n`, so `(m - 1 + p) % n = m - 1 + p ≥ m`, CONTRADICTION!
  -- If `p > n - m`, consider `b = n - p`! Note `0 < b < m`!
  -- Wait: then `m - 1 - b`? Even simpler: `n - 1 ∉ [0, m-1]`, so `(n - 1 + p) % n = p - 1 ∉ [0, m-1]`!
  -- Wait: if `p ≤ m`, then `p - 1 < m`, CONTRADICTION!
  -- So BOTH `p > n - m` AND `p > m`? No: `p ∣ n` and `p < n` implies `2 * p ≤ n` (in fact `3 * p ≤ n` since `n` is odd!!)!
  -- So `p ≤ n / 3`, which means EITHER `p ≤ n - m` OR `p ≤ m` (since `(n - m) + m = n > 2 * p`)!!
  have hpdvd : p ∣ n := per_dvd_n hn w
  have h2p : 2 * p ≤ n := by
    obtain ⟨q, hq⟩ := hpdvd
    have hq2 : 2 ≤ q := by
      by_contra hlt2
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    nlinarith
  let m := n - 2 * k
  have hm1 : 1 ≤ m := by omega
  have hmn : m < n := by omega
  by_cases hcase : p ≤ n - m
  · have hi := (hinv ⟨m - 2 + n - (n - 1), by omega⟩)
    -- Simply pick i = (m - 2) if m ≥ 2, else i = n - 1: wait just pick i with (i + 1) % n = m - 1!
    let i0 : Fin n := ⟨(m - 1 + n - 1) % n, Nat.mod_lt _ hn⟩
    have hi0 : (i0.val + 1) % n = m - 1 := by
      dsimp [i0]
      rw [Nat.mod_add_mod, show m - 1 + n - 1 + 1 = (m - 1) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hstep := (hinv i0).mpr (by rw [hi0]; omega)
    have hmod2 : (i0.val + p + 1) % n = m - 1 + p := by
      rw [show i0.val + p + 1 = (i0.val + 1) + p by omega, ← Nat.mod_add_mod, hi0]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod2] at hstep
    omega
  · have hpm : p ≤ m := by omega
    let i0 : Fin n := ⟨n - 2, by omega⟩
    have hi0 : (i0.val + 1) % n = n - 1 := by
      dsimp [i0]
      rw [show n - 2 + 1 = n - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod2 : (i0.val + p + 1) % n = p - 1 := by
      dsimp [i0]
      rw [show n - 2 + p + 1 = (p - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hstep := (hinv i0).mp (by rw [hmod2]; omega)
    rw [hi0] at hstep
    omega

private lemma chainL_rot_eq_chainR {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) :
    rot^[2 * h + 1 - 2 * k - 1] (chainL h k) = chainR h k := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  funext i
  rw [rot_iter_apply hn]
  simp only [chainL, chainR, decide_eq_decide]
  have hi := i.isLt
  by_cases hlt : i.val ≤ 2 * k
  · have hsum : i.val + (n - 2 * k - 1) < n := by omega
    rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hsum : i.val + (n - 2 * k - 1) = (i.val - 2 * k - 1) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma chain_step_right {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) :
    deBruijnAdj (rot^[2 * h + 1 - 2 * k] (chainL h k)) (chainR h (k - 1)) := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have h0 := congrFun heq ⟨0, hn⟩
    rw [rot_iter_apply hn] at h0
    simp only [chainL, chainR] at h0
    dsimp only [n] at h0
    have hmod : (2 * h + 1 - 2 * k) % (2 * h + 1) = 2 * h + 1 - 2 * k :=
      Nat.mod_eq_of_lt (by omega)
    simp only [zero_add, hmod] at h0
    have h1 : decide (2 * h + 1 - 2 * k ≤ 2 * h + 1 - 2 * k ∧
        (2 * h + 1 - 2 * k - (2 * h + 1 - 2 * k)) % 2 = 0) = true := by simp
    have h2 : decide (0 < 2 * (k - 1) ∧ 0 % 2 = 1) = false := by simp
    rw [h1, h2] at h0
    exact Bool.false_ne_true h0.symm
  · intro i hi
    rw [rot_iter_apply hn]
    simp only [chainL, chainR, decide_eq_decide]
    by_cases hlt : i < 2 * (k - 1)
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 + (n - 2 * k) < n)]
      omega
    · by_cases hlt2 : i + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 + (n - 2 * k) < n)]
        omega
      · rw [show i + 1 + (n - 2 * k) = (i + 1 - 2 * k) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

private lemma chain_step_left {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) :
    deBruijnAdj (chainL h (k - 1)) (rot^[2 * h] (chainL h k)) := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have hlast := congrFun heq ⟨2 * h, by omega⟩
    rw [rot_iter_apply hn] at hlast
    simp only [chainL] at hlast
    have hmod : (2 * h + 2 * h) % n = 2 * h - 1 := by
      rw [show 2 * h + 2 * h = (2 * h - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hmod] at hlast
    have h1 : decide (n - 2 * (k - 1) ≤ 2 * h ∧ (2 * h - (n - 2 * (k - 1))) % 2 = 0) = false := by
      simp only [decide_eq_false_iff_not, not_and]; omega
    have h2 : decide (n - 2 * k ≤ 2 * h - 1 ∧ (2 * h - 1 - (n - 2 * k)) % 2 = 0) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [h1, h2] at hlast
    exact Bool.false_ne_true hlast
  · intro i hi
    rw [rot_iter_apply hn]
    simp only [chainL, decide_eq_decide]
    by_cases h0 : i = 0
    · subst h0
      rw [show 0 + 2 * h = 2 * h by omega, Nat.mod_eq_of_lt (by omega : 2 * h < n)]
      omega
    · have hsum : i + 2 * h = (i - 1) + (2 * h + 1) := by omega
      have hlt : i - 1 < 2 * h + 1 := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega

private lemma chainL_h_adj_flip {h : ℕ} (hh : 0 < h) :
    deBruijnAdj (chainL h h) (flip (chainL h h)) := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have h0 := congrFun heq ⟨0, hn⟩
    simp [flip] at h0
  · intro i hi
    simp only [chainL, flip]
    have h1 : 2 * h + 1 - 2 * h = 1 := by omega
    simp only [h1]
    by_cases h0 : i = 0
    · subst h0; decide
    · have hi1 : 1 ≤ i := by omega
      have : (decide (1 ≤ i + 1 ∧ (i + 1 - 1) % 2 = 0)) = !(decide (1 ≤ i ∧ (i - 1) % 2 = 0)) := by
        by_cases hp : i % 2 = 0
        · have hm : (i - 1) % 2 = 1 := by omega
          simp [hp, hi1, hm]
        · have hp1 : i % 2 = 1 := by omega
          have hm : (i - 1) % 2 = 0 := by omega
          simp [hp1, hi1, hm]
      exact this

private lemma saturated_forces_chain {h : ℕ} (hh : 0 < h)
    {T : Finset (Word (2 * h + 1))} (hT : isIndependent T)
    (h0 : const0 (2 * h + 1) ∈ T)
    (hsat : ∀ w : Word (2 * h + 1), w ≠ const0 (2 * h + 1) → w ≠ const1 (2 * h + 1) →
      (T ∩ orbit w).card = ((orbit w).card - 1) / 2) :
    ∀ k ≤ h, chainL h k ∈ T ∧ chainR h k ∈ T := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  intro k
  induction k with
  | zero =>
    intro _
    rw [chainL_zero, chainR_zero]
    exact ⟨h0, h0⟩
  | succ k ih =>
    intro hkh
    obtain ⟨hLprev, hRprev⟩ := ih (by omega)
    let w := chainL h (k + 1)
    have hper : per hn w = n := chainL_per_eq_n (by omega) hkh
    have hw0 : w ≠ const0 n := by
      intro he
      have := (per_eq_one_iff hn w).mpr (Or.inl he)
      omega
    have hw1 : w ≠ const1 n := by
      intro he
      have := (per_eq_one_iff hn w).mpr (Or.inr he)
      omega
    have hcardO : (orbit w).card = n := (card_orbit hn w).trans hper
    have hcardT : (T ∩ orbit w).card = h := by
      have := hsat w hw0 hw1
      rw [hcardO] at this
      omega
    let P : ℕ → Bool := fun j => decide (rot^[j] w ∈ T)
    have horb_n : orbit w = (Finset.range n).image (fun j => rot^[j] w) := by
      rw [orbit_eq_range_per hn w, hper]
    have hP_card : ((Finset.range n).filter fun j => P j = true).card = h := by
      rw [← hcardT]
      symm
      apply Finset.card_bij (fun x hx => (Finset.mem_image.mp (horb_n ▸ (Finset.mem_inter.mp hx).2)).choose)
      · intro x hx
        have hspec := (Finset.mem_image.mp (horb_n ▸ (Finset.mem_inter.mp hx).2)).choose_spec
        refine Finset.mem_filter.mpr ⟨hspec.1,
          decide_eq_true (by rw [hspec.2]; exact (Finset.mem_inter.mp hx).1)⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_image.mp (horb_n ▸ (Finset.mem_inter.mp hx₁).2)).choose_spec.2
        have h2 := (Finset.mem_image.mp (horb_n ▸ (Finset.mem_inter.mp hx₂).2)).choose_spec.2
        rw [← h1, heq, h2]
      · intro j hj
        obtain ⟨hjr, hjp⟩ := Finset.mem_filter.mp hj
        have hmemT : rot^[j] w ∈ T := of_decide_eq_true hjp
        have hmemO : rot^[j] w ∈ orbit w := (mem_orbit_iff hn).mpr ⟨j, rfl⟩
        refine ⟨rot^[j] w, Finset.mem_inter.mpr ⟨hmemT, hmemO⟩, ?_⟩
        have hspec := (Finset.mem_image.mp (horb_n ▸ hmemO)).choose_spec
        have hlt1 : (Finset.mem_image.mp (horb_n ▸ hmemO)).choose < per hn w := by
          rw [hper]; exact Finset.mem_range.mp hspec.1
        have hlt2 : j < per hn w := by rw [hper]; exact Finset.mem_range.mp hjr
        exact (rot_iter_eq_iff hn w hlt1 hlt2).mp hspec.2
    have hP_ind : ∀ j < n - 1, ¬ (P j = true ∧ P (j + 1) = true) := by
      rintro j hj ⟨h1, h2⟩
      have hm1 : rot^[j] w ∈ T := of_decide_eq_true h1
      have hm2 : rot^[j + 1] w ∈ T := of_decide_eq_true h2
      have hne : rot^[j] w ≠ rot^[j + 1] w := by
        intro heq
        have := (rot_iter_eq_iff hn w (by omega) (by omega)).mp heq
        omega
      exact hT _ hm1 _ hm2 ⟨hne, Or.inl (by rw [Function.iterate_succ_apply']; exact rot_shiftsTo _)⟩
    have hnot_mid : P (n - 2 * (k + 1)) ≠ true := by
      intro hp
      have hm : rot^[n - 2 * (k + 1)] w ∈ T := of_decide_eq_true hp
      exact hT _ hm _ hRprev (chain_step_right (by omega) hkh)
    have hnot_last : P (2 * h) ≠ true := by
      intro hp
      have hm : rot^[2 * h] w ∈ T := of_decide_eq_true hp
      exact hT _ hLprev _ hm (chain_step_left (by omega) hkh)
    let m := n - 2 * (k + 1)
    let A := (Finset.range m).filter fun j => P j = true
    let B := (Finset.Ico (m + 1) (2 * h)).filter fun j => P j = true
    have hsub : ((Finset.range n).filter fun j => P j = true) ⊆ A ∪ B := by
      intro j hj
      obtain ⟨hjr, hjp⟩ := Finset.mem_filter.mp hj
      have hjlt : j < n := Finset.mem_range.mp hjr
      by_cases h1 : j < m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hjp⟩)
      · have hne1 : j ≠ m := fun he => hnot_mid (by change P m = true; rwa [← he])
        have hne2 : j ≠ 2 * h := fun he => hnot_last (by rwa [← he])
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hjp⟩)
    have hA_spec := odd_path_indep_le_and_force (h - (k + 1)) P (fun j hj => hP_ind j (by omega))
    have hm_eq : m = 2 * (h - (k + 1)) + 1 := by omega
    have hA_le : A.card ≤ h - (k + 1) + 1 := by
      simpa only [A, hm_eq] using hA_spec.1
    have hB_le : B.card ≤ k := by
      have hB_eq : B.card = ((Finset.range (2 * k)).filter fun t => P (m + 1 + t) = true).card := by
        apply Finset.card_bij (fun j _ => j - (m + 1))
        · intro j hj
          obtain ⟨hjI, hjp⟩ := Finset.mem_filter.mp hj
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hjI
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rwa [show m + 1 + (j - (m + 1)) = j by omega]
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).1
          have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).1
          omega
        · intro t ht
          obtain ⟨htr, htp⟩ := Finset.mem_filter.mp ht
          have htlt : t < 2 * k := Finset.mem_range.mp htr
          exact ⟨m + 1 + t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, htp⟩, by omega⟩
      rw [hB_eq]
      exact even_path_indep_le k (fun t => P (m + 1 + t)) (fun t ht => by
        simpa [Nat.add_assoc] using hP_ind (m + 1 + t) (by omega))
    have hAB : h ≤ A.card + B.card := by
      rw [← hP_card]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    have hA_eq : A.card = h - (k + 1) + 1 := by omega
    obtain ⟨hP0, hPend⟩ := hA_spec.2 (by simpa only [A, hm_eq] using hA_eq)
    refine ⟨of_decide_eq_true hP0, ?_⟩
    have hRmem : rot^[2 * (h - (k + 1))] w ∈ T := of_decide_eq_true hPend
    have heqR : 2 * (h - (k + 1)) = 2 * h + 1 - 2 * (k + 1) - 1 := by omega
    rwa [heqR, chainL_rot_eq_chainR (by omega) hkh] at hRmem

private lemma indepNum_le_orbits (h : ℕ) (hh : 0 < h) :
    indepNum (2 * h + 1) ≤ 1 + ∑ C ∈ Orbits (2 * h + 1), (C.card - 1) / 2 := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  obtain ⟨T, hT, hTcard⟩ := maximum_exists n
  rw [← hTcard]
  have hsum_bound : ∀ C ∈ Orbits n, (T ∩ C).card ≤
      (if C = orbit (const0 n) ∨ C = orbit (const1 n) then 1 else 0) + (C.card - 1) / 2 := by
    intro C hC
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC
    by_cases h0 : orbit w = orbit (const0 n)
    · rw [h0, orbit_const0 hn]
      simp only [true_or, ite_true, Finset.card_singleton, Nat.sub_self, Nat.zero_div, add_zero]
      exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    · by_cases h1 : orbit w = orbit (const1 n)
      · rw [h1, orbit_const1 hn]
        simp only [or_true, ite_true, Finset.card_singleton, Nat.sub_self, Nat.zero_div, add_zero]
        exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      · simp only [h0, h1, or_self, ite_false, zero_add]
        have hw0 : w ≠ const0 n := fun he => h0 (he ▸ rfl)
        have hw1 : w ≠ const1 n := fun he => h1 (he ▸ rfl)
        exact orbit_indep_le hT hw0 hw1
  have h0_mem : orbit (const0 n) ∈ Orbits n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h1_mem : orbit (const1 n) ∈ Orbits n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h01_ne : orbit (const0 n) ≠ orbit (const1 n) := by
    rw [orbit_const0 hn, orbit_const1 hn]
    intro heq
    have hmem : const0 n ∈ ({const1 n} : Finset (Word n)) := heq ▸ Finset.mem_singleton_self _
    have hfun := congrFun (Finset.mem_singleton.mp hmem) ⟨0, hn⟩
    exact Bool.false_ne_true hfun
  have hconst_sum : ∑ C ∈ Orbits n,
      (if C = orbit (const0 n) ∨ C = orbit (const1 n) then 1 else 0) = 2 := by
    have hfilt : (Orbits n).filter (fun C => C = orbit (const0 n) ∨ C = orbit (const1 n)) =
        {orbit (const0 n), orbit (const1 n)} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨h0_mem, Or.inl rfl⟩
        · exact ⟨h1_mem, Or.inr rfl⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_pair h01_ne]
  have hle2 : T.card ≤ 2 + ∑ C ∈ Orbits n, (C.card - 1) / 2 := by
    rw [card_eq_sum_orbits hn T]
    calc ∑ C ∈ Orbits n, (T ∩ C).card
        ≤ ∑ C ∈ Orbits n, ((if C = orbit (const0 n) ∨ C = orbit (const1 n) then 1 else 0) + (C.card - 1) / 2) :=
          Finset.sum_le_sum hsum_bound
      _ = 2 + ∑ C ∈ Orbits n, (C.card - 1) / 2 := by
          rw [Finset.sum_add_distrib, hconst_sum]
  by_contra hgt
  have hgt' : ¬ T.card ≤ 1 + ∑ C ∈ Orbits n, (C.card - 1) / 2 := hgt
  have heq : T.card = 2 + ∑ C ∈ Orbits n, (C.card - 1) / 2 := by omega
  have hsum_eq : ∑ C ∈ Orbits n, (T ∩ C).card =
      ∑ C ∈ Orbits n, ((if C = orbit (const0 n) ∨ C = orbit (const1 n) then 1 else 0) + (C.card - 1) / 2) := by
    rw [← card_eq_sum_orbits hn T, Finset.sum_add_distrib, hconst_sum, heq]
  have hall_eq : ∀ C ∈ Orbits n, (T ∩ C).card =
      (if C = orbit (const0 n) ∨ C = orbit (const1 n) then 1 else 0) + (C.card - 1) / 2 :=
    (Finset.sum_eq_sum_iff_of_le hsum_bound).mp hsum_eq
  have h0_in : const0 n ∈ T := by
    have hc := hall_eq (orbit (const0 n)) h0_mem
    rw [orbit_const0 hn] at hc
    simp only [true_or, ite_true, Finset.card_singleton, Nat.sub_self, Nat.zero_div, add_zero] at hc
    have hne : (T ∩ {const0 n}).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxT, hx0⟩ := Finset.mem_inter.mp hx
    rwa [Finset.mem_singleton.mp hx0] at hxT
  have h1_in : const1 n ∈ T := by
    have hc := hall_eq (orbit (const1 n)) h1_mem
    rw [orbit_const1 hn] at hc
    simp only [or_true, ite_true, Finset.card_singleton, Nat.sub_self, Nat.zero_div, add_zero] at hc
    have hne : (T ∩ {const1 n}).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxT, hx1⟩ := Finset.mem_inter.mp hx
    rwa [Finset.mem_singleton.mp hx1] at hxT
  have hsat : ∀ w : Word n, w ≠ const0 n → w ≠ const1 n →
      (T ∩ orbit w).card = ((orbit w).card - 1) / 2 := by
    intro w hw0 hw1
    have hne0 : orbit w ≠ orbit (const0 n) := by
      intro h; rw [orbit_const0 hn] at h
      exact hw0 (Finset.mem_singleton.mp (h ▸ self_mem_orbit hn w))
    have hne1 : orbit w ≠ orbit (const1 n) := by
      intro h; rw [orbit_const1 hn] at h
      exact hw1 (Finset.mem_singleton.mp (h ▸ self_mem_orbit hn w))
    have hc := hall_eq (orbit w) (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    simpa [hne0, hne1] using hc
  have hL_in : chainL h h ∈ T := (saturated_forces_chain hh hT h0_in hsat h le_rfl).1
  let Tf := T.image flip
  have hTf_ind : isIndependent Tf := isIndependent_image_flip hT
  have hTf_0 : const0 n ∈ Tf :=
    Finset.mem_image.mpr ⟨const1 n, h1_in, by funext i; rfl⟩
  have hTf_sat : ∀ w : Word n, w ≠ const0 n → w ≠ const1 n →
      (Tf ∩ orbit w).card = ((orbit w).card - 1) / 2 := by
    intro w hw0 hw1
    have hfw0 : flip w ≠ const0 n := fun he => hw1 (by
      have := congrArg flip he; rw [flip_flip] at this; exact this)
    have hfw1 : flip w ≠ const1 n := fun he => hw0 (by
      have := congrArg flip he; rw [flip_flip] at this; exact this)
    have hinter : Tf ∩ orbit w = (T ∩ orbit (flip w)).image flip := by
      ext u
      simp only [Tf, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hvT, rfl⟩, hvo⟩
        refine ⟨v, ⟨hvT, ?_⟩, rfl⟩
        rw [orbit_flip]
        exact Finset.mem_image.mpr ⟨flip v, hvo, flip_flip v⟩
      · rintro ⟨v, ⟨hvT, hvo⟩, rfl⟩
        refine ⟨⟨v, hvT, rfl⟩, ?_⟩
        rw [orbit_flip] at hvo
        obtain ⟨u', hu', hu'eq⟩ := Finset.mem_image.mp hvo
        have : flip v = u' := by rw [← hu'eq, flip_flip]
        rwa [this]
    rw [hinter, Finset.card_image_of_injective _ flip_inj, hsat (flip w) hfw0 hfw1,
      orbit_flip, Finset.card_image_of_injective _ flip_inj]
  have hLf_in : chainL h h ∈ Tf := (saturated_forces_chain hh hTf_ind hTf_0 hTf_sat h le_rfl).1
  obtain ⟨u, huT, huf⟩ := Finset.mem_image.mp hLf_in
  have hu_eq : u = flip (chainL h h) := by
    have := congrArg flip huf
    rw [flip_flip] at this
    exact this
  rw [hu_eq] at huT
  exact hT _ hL_in _ huT (chainL_h_adj_flip hh)

/-! ## Section 3: Fourier half-plane cut independent set -/

private def headless {n : ℕ} (w : Word (n + 1)) : Word n := fun i => w i.succ
private def lastless {n : ℕ} (w : Word (n + 1)) : Word n := fun i => w i.castSucc

private lemma shiftsTo_iff_hl {n : ℕ} {u v : Word (n + 1)} :
    shiftsTo u v ↔ headless u = lastless v := by
  constructor
  · intro h
    funext i
    exact h i.val (by omega)
  · intro h i hi
    exact congrFun h ⟨i, by omega⟩

private lemma lastless_rot {n : ℕ} (w : Word (n + 1)) :
    lastless (rot w) = headless w := by
  funext i
  rw [lastless, headless, rot_apply (Nat.succ_pos n)]
  congr 1
  apply Fin.ext
  have hi := i.isLt
  simp only [Fin.val_castSucc]
  exact Nat.mod_eq_of_lt (by omega)

private noncomputable def zeta (h : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) / ((2 * h + 1 : ℕ) : ℝ))

private lemma zeta_pow_eq (h k : ℕ) :
    (zeta h) ^ k = Complex.exp (2 * Real.pi * Complex.I * ((h * k : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma zeta_pow_n (h : ℕ) : (zeta h) ^ (2 * h + 1) = 1 := by
  rw [zeta_pow_eq]
  have hn0 : (((2 * h + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have harg : (2 * Real.pi * Complex.I * ((h * (2 * h + 1) : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ) : ℂ) =
      (h : ℕ) * (2 * Real.pi * Complex.I) := by
    have hn0' : (2 * (h : ℂ) + 1) ≠ 0 := by exact_mod_cast hn0
    push_cast
    field_simp [hn0']
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

private lemma zeta_ne_zero (h : ℕ) : zeta h ≠ 0 := Complex.exp_ne_zero _

private lemma zeta_ne_one {h : ℕ} (hh : 0 < h) : zeta h ≠ 1 := by
  intro heq
  unfold zeta at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have him := congrArg Complex.im hm
  simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one,
    Complex.intCast_im, Complex.intCast_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_ofNat] at him
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2 : 2 * Real.pi * (h : ℝ) / ((2 * h + 1 : ℕ) : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have : (2 : ℂ).re = 2 := rfl
    have : (2 : ℂ).im = 0 := rfl
    simp_all [mul_comm, mul_assoc, mul_left_comm]
  have h1 : (h : ℝ) / ((2 * h + 1 : ℕ) : ℝ) = (m : ℝ) := by
    have h3 : (2 * Real.pi) * ((h : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      linarith [mul_div_assoc (2 * Real.pi) (h : ℝ) ((2 * h + 1 : ℕ) : ℝ)]
    exact mul_left_cancel₀ h2pi h3
  have h2' : (h : ℝ) = (m : ℝ) * ((2 * h + 1 : ℕ) : ℝ) := (div_eq_iff (ne_of_gt hn)).mp h1
  have h2z : (h : ℤ) = m * (2 * h + 1 : ℤ) := by exact_mod_cast h2'
  have hm0 : m ≠ 0 := by intro rfl; simp at h2z; omega
  have hge : (2 * h + 1 : ℤ) ≤ |m * (2 * h + 1 : ℤ)| := by
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * h + 1)]
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    nlinarith
  rw [← h2z, abs_of_nonneg (by omega : (0 : ℤ) ≤ h)] at hge
  omega

private lemma zeta_im_pos {h : ℕ} (hh : 0 < h) : 0 < (zeta h).im := by
  unfold zeta
  have harg : (2 * Real.pi * Complex.I * (h : ℝ) / ((2 * h + 1 : ℕ) : ℝ) : ℂ) =
      (((2 * Real.pi * (h : ℝ) / ((2 * h + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  simp only [zero_add, mul_one, mul_zero, add_zero]
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hlt : (2 * (h : ℝ)) < ((2 * h + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpos : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]

private lemma sum_zeta_eq_zero {h : ℕ} (hh : 0 < h) :
    ∑ j : Fin (2 * h + 1), (zeta h) ^ j.val = 0 := by
  have h1 : ∑ j ∈ Finset.range (2 * h + 1), (zeta h) ^ j = 0 := by
    have hg := geom_sum_mul (zeta h) (2 * h + 1)
    rw [zeta_pow_n h, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (zeta_ne_one hh))
  rw [← Fin.sum_univ_eq_sum_range] at h1
  exact h1

private noncomputable def F (h : ℕ) (w : Word (2 * h + 1)) : ℂ :=
  ∑ j : Fin (2 * h + 1), if w j then (zeta h) ^ j.val else 0

private noncomputable def H (h : ℕ) (x : Word (2 * h)) : ℂ :=
  ∑ j : Fin (2 * h), if x j then (zeta h) ^ (j.val + 1) else 0

private lemma F_eq_headless (h : ℕ) (w : Word (2 * h + 1)) :
    F h w = (if w 0 then (1 : ℂ) else 0) + H h (headless w) := by
  unfold F H headless
  rw [Fin.sum_univ_succ]
  simp

private lemma F_im_eq_H_im (h : ℕ) (w : Word (2 * h + 1)) :
    (F h w).im = (H h (headless w)).im := by
  rw [F_eq_headless, Complex.add_im]
  by_cases h0 : w 0 <;> simp [h0]

private lemma zeta_mul_F (h : ℕ) (w : Word (2 * h + 1)) :
    zeta h * F h w = H h (lastless w) + (if w (Fin.last (2 * h)) then (1 : ℂ) else 0) := by
  unfold F H lastless
  rw [Finset.mul_sum, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hw : w j.castSucc <;> simp [hw, pow_succ']
  · by_cases hw : w (Fin.last (2 * h))
    · simp only [hw, ite_true, Fin.val_last, ← pow_succ', zeta_pow_n]
    · simp [hw]

private lemma F_rot (h : ℕ) (w : Word (2 * h + 1)) :
    zeta h * F h (rot w) = F h w := by
  rw [zeta_mul_F, lastless_rot, F_eq_headless]
  have hlast : rot w (Fin.last (2 * h)) = w 0 := by
    rw [rot_apply (by omega)]
    congr 1; apply Fin.ext; simp
  rw [hlast, add_comm]

private lemma F_rot_eq (h : ℕ) (w : Word (2 * h + 1)) :
    F h (rot w) = (zeta h)⁻¹ * F h w := by
  have := congrArg ((zeta h)⁻¹ * ·) (F_rot h w)
  rwa [← mul_assoc, inv_mul_cancel₀ (zeta_ne_zero h), one_mul] at this

private lemma F_rot_iter (h k : ℕ) (w : Word (2 * h + 1)) :
    F h (rot^[k] w) = ((zeta h)⁻¹) ^ k * F h w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', F_rot_eq, ih, pow_succ', mul_assoc]

private lemma H_const0 (h : ℕ) : H h (const0 (2 * h)) = 0 := by
  simp [H, const0]

private lemma H_const1 {h : ℕ} (hh : 0 < h) : H h (const1 (2 * h)) = -1 := by
  have hsum := sum_zeta_eq_zero hh
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.val_zero, pow_zero, Fin.val_succ] at hsum
  have hH : H h (const1 (2 * h)) = ∑ j : Fin (2 * h), (zeta h) ^ (j.val + 1) := by
    simp [H, const1]
  rw [hH]
  exact eq_neg_of_add_eq_zero_right hsum

private lemma per_eq_n_of_F_ne_zero {h : ℕ} (hh : 0 < h) {w : Word (2 * h + 1)}
    (hF : F h w ≠ 0) : per (show 0 < 2 * h + 1 by omega) w = 2 * h + 1 := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  let k := per hn w
  have hk_dvd : k ∣ n := per_dvd_n hn w
  have hrot : rot^[k] w = w := rot_pow_per hn w
  have hFk := F_rot_iter h k w
  rw [hrot] at hFk
  have hzk : ((zeta h)⁻¹) ^ k = 1 := by
    have := mul_right_cancel₀ hF (hFk.symm.trans (one_mul (F h w)).symm)
    exact this
  have hzk' : (zeta h) ^ k = 1 := by
    rw [inv_pow, inv_eq_one] at hzk; exact hzk
  rw [zeta_pow_eq, Complex.exp_eq_one_iff] at hzk'
  obtain ⟨m, hm⟩ := hzk'
  have him := congrArg Complex.im hm
  simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one,
    Complex.intCast_im, Complex.intCast_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_ofNat] at him
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2 : 2 * Real.pi * ((h * k : ℕ) : ℝ) / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have h2pi_re : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    rw [h2pi_re, zero_add] at him
    exact him
  have hratio : ((h * k : ℕ) : ℝ) / (n : ℝ) = (m : ℝ) := by
    have h3 : (2 * Real.pi) * (((h * k : ℕ) : ℝ) / (n : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
      linarith [mul_div_assoc (2 * Real.pi) ((h * k : ℕ) : ℝ) (n : ℝ)]
    exact mul_left_cancel₀ h2pi h3
  have hmul : ((h * k : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := (div_eq_iff (ne_of_gt hnpos)).mp hratio
  have hmulz : ((h * k : ℕ) : ℤ) = m * (n : ℤ) := by exact_mod_cast hmul
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    have : m * (n : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by omega)
    omega
  have hndvd : n ∣ h * k := by
    refine ⟨m.toNat, ?_⟩
    have hm' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have : ((h * k : ℕ) : ℤ) = ((n * m.toNat : ℕ) : ℤ) := by
      rw [Nat.cast_mul (α := ℤ) n m.toNat, hm', mul_comm (n : ℤ) m]; exact hmulz
    exact_mod_cast this
  have hcop : Nat.Coprime n h := by
    have : Nat.Coprime (2 * h + 1) h := by
      rw [Nat.coprime_comm]
      have := Nat.coprime_mul_left_add_right h 1 2
      simpa [Nat.mul_comm] using this.mpr (Nat.coprime_one_right h)
    exact this
  have hndvd_k : n ∣ k := hcop.dvd_of_dvd_mul_left hndvd
  exact Nat.le_antisymm (Nat.le_of_dvd hn hk_dvd) (Nat.le_of_dvd (per_pos hn w) hndvd_k)

/-! Zero-Fourier cycle coloring -/

private noncomputable def zeroBit (h : ℕ) (x : Word (2 * h)) : Bool :=
  decide (H h x = -1)

private noncomputable def zeroWord (h : ℕ) (x : Word (2 * h)) : Word (2 * h + 1) :=
  Fin.snoc x (zeroBit h x)

private noncomputable def stepZ (h : ℕ) (x : Word (2 * h)) : Word (2 * h) :=
  headless (zeroWord h x)

private lemma F_zeroWord_eq_zero {h : ℕ} {x : Word (2 * h)}
    (hx : H h x = 0 ∨ H h x = -1) : F h (zeroWord h x) = 0 := by
  have hlast : lastless (zeroWord h x) = x := by
    funext i; simp [lastless, zeroWord]
  have hbit : zeroWord h x (Fin.last (2 * h)) = zeroBit h x := by
    simp [zeroWord]
  have hz := zeta_mul_F h (zeroWord h x)
  rw [hlast, hbit] at hz
  have hrhs : H h x + (if zeroBit h x then (1 : ℂ) else 0) = 0 := by
    rcases hx with h0 | hm1
    · have hne : H h x ≠ -1 := by rw [h0]; norm_num
      simp [zeroBit, h0, hne]
    · simp [zeroBit, hm1]
  rw [hrhs] at hz
  exact (mul_eq_zero.mp hz).resolve_left (zeta_ne_zero h)

private lemma zeroWord_of_F_eq_zero {h : ℕ} {w : Word (2 * h + 1)} (hF : F h w = 0) :
    (H h (lastless w) = 0 ∨ H h (lastless w) = -1) ∧
    (H h (headless w) = 0 ∨ H h (headless w) = -1) ∧
    w = zeroWord h (lastless w) ∧
    headless w = stepZ h (lastless w) := by
  have h1 := zeta_mul_F h w
  rw [hF, mul_zero] at h1
  have h2 := F_eq_headless h w
  rw [hF] at h2
  have hl : H h (lastless w) = 0 ∨ H h (lastless w) = -1 := by
    cases hb : w (Fin.last (2 * h))
    · left; simp only [hb, Bool.false_eq_true, ite_false, add_zero] at h1; exact h1.symm
    · right; simp only [hb, ite_true] at h1; exact eq_neg_of_add_eq_zero_left h1.symm
  have hh : H h (headless w) = 0 ∨ H h (headless w) = -1 := by
    cases hb : w 0
    · left; simp only [hb, Bool.false_eq_true, ite_false, zero_add] at h2; exact h2.symm
    · right; simp only [hb, ite_true] at h2; exact eq_neg_of_add_eq_zero_right h2.symm
  have hw : w = zeroWord h (lastless w) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [zeroWord, Fin.snoc_last, zeroBit]
      cases hb : w (Fin.last (2 * h))
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero] at h1
        have h0 : H h (lastless w) = 0 := h1.symm
        have hne : H h (lastless w) ≠ -1 := by rw [h0]; norm_num
        simp [hne]
      · simp only [hb, ite_true] at h1
        have hm1 : H h (lastless w) = -1 := eq_neg_of_add_eq_zero_left h1.symm
        simp [hm1]
    · simp [zeroWord, lastless]
  refine ⟨hl, hh, hw, ?_⟩
  unfold stepZ
  exact congrArg headless hw

private lemma rot_zeroWord {h : ℕ} {x : Word (2 * h)} (hx : H h x = 0 ∨ H h x = -1) :
    rot (zeroWord h x) = zeroWord h (stepZ h x) := by
  have hF0 : F h (zeroWord h x) = 0 := F_zeroWord_eq_zero hx
  have hFr : F h (rot (zeroWord h x)) = 0 := by
    rw [F_rot_eq, hF0, mul_zero]
  have hspec := zeroWord_of_F_eq_zero hFr
  rw [lastless_rot] at hspec
  exact hspec.2.2.1

private lemma stepZ_mem {h : ℕ} {x : Word (2 * h)} (hx : H h x = 0 ∨ H h x = -1) :
    H h (stepZ h x) = 0 ∨ H h (stepZ h x) = -1 := by
  have hF0 := F_zeroWord_eq_zero hx
  have hspec := zeroWord_of_F_eq_zero hF0
  exact hspec.2.1

private lemma stepZ_iter_eq {h : ℕ} {w : Word (2 * h + 1)} (hF : F h w = 0) (k : ℕ) :
    lastless (rot^[k] w) = (stepZ h)^[k] (lastless w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lastless_rot]
    have hFk : F h (rot^[k] w) = 0 := by rw [F_rot_iter, hF, mul_zero]
    rw [(zeroWord_of_F_eq_zero hFk).2.2.2, ih]

private lemma lastless_inj_of_F_eq_zero {h : ℕ} {u v : Word (2 * h + 1)}
    (hu : F h u = 0) (hv : F h v = 0) (heq : lastless u = lastless v) : u = v := by
  rw [(zeroWord_of_F_eq_zero hu).2.2.1, (zeroWord_of_F_eq_zero hv).2.2.1, heq]

private noncomputable def orbitRep (n : ℕ) (w : Word n) : Word n :=
  if h : (orbit w).Nonempty then h.choose else w

private lemma orbitRep_mem {n : ℕ} (hn : 0 < n) (w : Word n) :
    orbitRep n w ∈ orbit w := by
  unfold orbitRep
  have hne : (orbit w).Nonempty := ⟨w, self_mem_orbit hn w⟩
  simp only [hne, dif_pos]
  exact hne.choose_spec

private lemma orbitRep_eq_of_mem {n : ℕ} (hn : 0 < n) {u v : Word n} (hv : v ∈ orbit u) :
    orbitRep n v = orbitRep n u := by
  have hne1 : (orbit v).Nonempty := ⟨v, self_mem_orbit hn v⟩
  have hne2 : (orbit u).Nonempty := ⟨u, self_mem_orbit hn u⟩
  simp only [orbitRep, hne1, hne2, dif_pos]
  have aux : ∀ s₁ s₂ : Finset (Word n), s₁ = s₂ →
      ∀ (h1 : s₁.Nonempty) (h2 : s₂.Nonempty), h1.choose = h2.choose := by
    rintro s _ rfl _ _; rfl
  exact aux _ _ (orbit_eq_of_mem hn hv) hne1 hne2

private lemma exists_posInOrbit {n : ℕ} (hn : 0 < n) (w : Word n) :
    ∃ k : ℕ, rot^[k] (orbitRep n w) = w :=
  (mem_orbit_iff hn).mp (by
    rw [orbit_eq_of_mem hn (orbitRep_mem hn w)]
    exact self_mem_orbit hn w)

private noncomputable def posInOrbit {n : ℕ} (hn : 0 < n) (w : Word n) : ℕ :=
  Nat.find (exists_posInOrbit hn w)

private lemma posInOrbit_spec {n : ℕ} (hn : 0 < n) (w : Word n) :
    rot^[posInOrbit hn w] (orbitRep n w) = w :=
  Nat.find_spec (exists_posInOrbit hn w)

private lemma posInOrbit_lt_per {n : ℕ} (hn : 0 < n) (w : Word n) :
    posInOrbit hn w < per hn (orbitRep n w) := by
  let r := orbitRep n w
  have hw : w ∈ orbit r := by
    rw [orbit_eq_of_mem hn (orbitRep_mem hn w)]
    exact self_mem_orbit hn w
  rw [orbit_eq_range_per hn r] at hw
  obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp hw
  have hle : posInOrbit hn w ≤ k := Nat.find_min' (exists_posInOrbit hn w) hkw
  exact lt_of_le_of_lt hle (Finset.mem_range.mp hk)

private lemma posInOrbit_rot {n : ℕ} (hn : 0 < n) (w : Word n) :
    posInOrbit hn (rot w) = (posInOrbit hn w + 1) % per hn (orbitRep n w) := by
  let r := orbitRep n w
  have hrep : orbitRep n (rot w) = r := orbitRep_eq_of_mem hn ((mem_orbit_iff hn).mpr ⟨1, rfl⟩)
  have h1 : rot^[posInOrbit hn (rot w)] r = rot w := by
    rw [← hrep]; exact posInOrbit_spec hn (rot w)
  have h2 : rot^[(posInOrbit hn w + 1) % per hn r] r = rot w := by
    have hpow : rot^[posInOrbit hn w + 1] r = rot w := by
      rw [Function.iterate_succ_apply' rot, posInOrbit_spec hn w]
    have hdiv : rot^[per hn r * ((posInOrbit hn w + 1) / per hn r)] r = r :=
      (rot_pow_eq_iff_per_dvd hn r _).mpr (dvd_mul_right _ _)
    have hsplit : (posInOrbit hn w + 1) % per hn r + per hn r * ((posInOrbit hn w + 1) / per hn r) =
        posInOrbit hn w + 1 := by
      rw [add_comm]; exact Nat.div_add_mod _ _
    calc rot^[(posInOrbit hn w + 1) % per hn r] r
        = rot^[(posInOrbit hn w + 1) % per hn r] (rot^[per hn r * ((posInOrbit hn w + 1) / per hn r)] r) := by
          rw [hdiv]
      _ = rot^[posInOrbit hn w + 1] r := by rw [← rot_iter_add, hsplit]
      _ = rot w := hpow
  have hlt1 : posInOrbit hn (rot w) < per hn r := hrep ▸ posInOrbit_lt_per hn (rot w)
  have hlt2 : (posInOrbit hn w + 1) % per hn r < per hn r := Nat.mod_lt _ (per_pos hn r)
  exact (rot_iter_eq_iff hn r hlt1 hlt2).mp (h1.trans h2.symm)

private noncomputable def colorA (h : ℕ) (x : Word (2 * h)) : Bool :=
  if H h x = 0 ∨ H h x = -1 then
    decide (posInOrbit (show 0 < 2 * h + 1 by omega) (zeroWord h x) % 2 = 1)
  else
    decide (0 < (H h x).im)

private lemma colorA_const1 {h : ℕ} (hh : 0 < h) : colorA h (const1 (2 * h)) = false := by
  have hH := H_const1 hh
  have hn : 0 < 2 * h + 1 := by omega
  have hzw : zeroWord h (const1 (2 * h)) = const1 (2 * h + 1) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [zeroWord, zeroBit, hH, const1]
    · simp [zeroWord, const1]
  have hrep : orbitRep (2 * h + 1) (const1 (2 * h + 1)) = const1 (2 * h + 1) := by
    have := orbitRep_mem hn (const1 (2 * h + 1))
    rw [orbit_const1 hn, Finset.mem_singleton] at this
    exact this
  have hpos : posInOrbit hn (const1 (2 * h + 1)) = 0 := by
    have hlt := posInOrbit_lt_per hn (const1 (2 * h + 1))
    rw [hrep, (per_eq_one_iff hn _).mpr (Or.inr rfl)] at hlt
    omega
  simp [colorA, hH, hzw, hpos]

private lemma colorA_im_pos {h : ℕ} {x : Word (2 * h)} (him : 0 < (H h x).im) :
    colorA h x = true := by
  have hne0 : H h x ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him; linarith
  have hnem1 : H h x ≠ -1 := fun hm1 => by rw [hm1, Complex.neg_im, Complex.one_im] at him; linarith
  simp [colorA, hne0, hnem1, him]

private lemma colorA_im_neg {h : ℕ} {x : Word (2 * h)} (him : (H h x).im < 0) :
    colorA h x = false := by
  have hne0 : H h x ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him; linarith
  have hnem1 : H h x ≠ -1 := fun hm1 => by rw [hm1, Complex.neg_im, Complex.one_im] at him; linarith
  have hnot : ¬ (0 < (H h x).im) := by linarith
  simp [colorA, hne0, hnem1, hnot]

private noncomputable def cutSet (h : ℕ) : Finset (Word (2 * h + 1)) :=
  Finset.univ.filter fun w => colorA h (lastless w) = true ∧ colorA h (headless w) = false

private noncomputable def fourierIndep (h : ℕ) : Finset (Word (2 * h + 1)) :=
  insert (const1 (2 * h + 1)) (cutSet h)

private lemma const1_notMem_cutSet {h : ℕ} (hh : 0 < h) :
    const1 (2 * h + 1) ∉ cutSet h := by
  intro hm
  have h1 := (Finset.mem_filter.mp hm).2.1
  have hl : lastless (const1 (2 * h + 1)) = const1 (2 * h) := rfl
  rw [hl, colorA_const1 hh] at h1
  exact Bool.false_ne_true h1

private lemma fourierIndep_isIndependent {h : ℕ} (hh : 0 < h) :
    isIndependent (fourierIndep h) := by
  intro u hu v hv ⟨hne, hadj⟩
  have no_shift : ∀ a ∈ fourierIndep h, ∀ b ∈ fourierIndep h, a ≠ b → ¬ shiftsTo a b := by
    intro a ha b hb hab hsh
    rw [shiftsTo_iff_hl] at hsh
    rcases Finset.mem_insert.mp ha with rfl | haC
    · rcases Finset.mem_insert.mp hb with rfl | hbC
      · exact hab rfl
      · have hlb := (Finset.mem_filter.mp hbC).2.1
        have hhl : headless (const1 (2 * h + 1)) = const1 (2 * h) := rfl
        rw [← hsh, hhl, colorA_const1 hh] at hlb
        exact Bool.false_ne_true hlb
    · rcases Finset.mem_insert.mp hb with rfl | hbC
      · -- a ∈ cutSet, headless a = lastless const1 = const1 (2*h), a ≠ const1 -> a 0 = false
        have ha0 : a 0 = false := by
          by_contra htrue
          have ha0t : a 0 = true := by cases h' : a 0 <;> simp_all
          apply hab
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact ha0t
          · exact congrFun hsh j
        have hF : F h a = -1 := by
          rw [F_eq_headless, ha0, hsh]
          have hl1 : lastless (const1 (2 * h + 1)) = const1 (2 * h) := rfl
          rw [hl1, H_const1 hh]
          simp
        have hmul := zeta_mul_F h a
        rw [hF, mul_neg_one] at hmul
        have him : (H h (lastless a)).im < 0 := by
          have h1 := congrArg Complex.im hmul
          have hbit : (if a (Fin.last (2 * h)) then (1 : ℂ) else 0).im = 0 := by
            by_cases hb : a (Fin.last (2 * h)) <;> simp [hb]
          rw [Complex.add_im, hbit, add_zero, Complex.neg_im] at h1
          linarith [zeta_im_pos hh]
        have hca := (Finset.mem_filter.mp haC).2.1
        rw [colorA_im_neg him] at hca
        exact Bool.false_ne_true hca
      · have h1 := (Finset.mem_filter.mp haC).2.2
        have h2 := (Finset.mem_filter.mp hbC).2.1
        rw [hsh, h2] at h1
        exact Bool.false_ne_true h1.symm
  rcases hadj with hsh | hsh
  · exact no_shift u hu v hv hne hsh
  · exact no_shift v hv u hu hne.symm hsh

/-! Counting transitions on nonzero-Fourier orbits (4-case angle lemma) -/

private lemma sin_pos_of_Ioo {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 hpi

private lemma sin_neg_of_Ioo {x : ℝ} (hpi : Real.pi < x) (h2pi : x < 2 * Real.pi) : Real.sin x < 0 := by
  have := Real.sin_pos_of_pos_of_lt_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

private lemma angle_step_transitions {h : ℕ} (hh : 0 < h) (θ₀ : ℝ)
    (hθ0 : 0 ≤ θ₀) (hθhi : θ₀ < 2 * Real.pi / ((2 * h + 1 : ℕ) : ℝ))
    (c : Fin (2 * h + 1) → Bool)
    (hpos : ∀ j : Fin (2 * h + 1),
      0 < Real.sin (θ₀ + (j.val : ℝ) * (Real.pi + Real.pi / ((2 * h + 1 : ℕ) : ℝ))) → c j = true)
    (hneg : ∀ j : Fin (2 * h + 1),
      Real.sin (θ₀ + (j.val : ℝ) * (Real.pi + Real.pi / ((2 * h + 1 : ℕ) : ℝ))) < 0 → c j = false) :
    (Finset.univ.filter fun j : Fin (2 * h + 1) =>
      c j = true ∧ c ⟨(j.val + 1) % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ = false).card = h := by
  let n := 2 * h + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let δ : ℝ := Real.pi / (n : ℝ)
  have hδ_pos : 0 < δ := div_pos hpi hn_pos
  have hnδ : (n : ℝ) * δ = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hn_pos)
  have hθhi' : θ₀ < 2 * δ := by
    dsimp [δ]; rw [← mul_div_assoc]; exact hθhi
  -- Evaluate sin(θ₀ + j*(π + δ)) for even j = 2t and odd j = 2t+1
  have heven_sin : ∀ t : ℕ, Real.sin (θ₀ + ((2 * t : ℕ) : ℝ) * (Real.pi + δ)) =
      Real.sin (θ₀ + (2 * t : ℝ) * δ) := by
    intro t
    have : θ₀ + ((2 * t : ℕ) : ℝ) * (Real.pi + δ) = (θ₀ + (2 * t : ℝ) * δ) + (t : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have hodd_sin : ∀ t : ℕ, Real.sin (θ₀ + ((2 * t + 1 : ℕ) : ℝ) * (Real.pi + δ)) =
      Real.sin (θ₀ + Real.pi + (2 * t + 1 : ℝ) * δ) := by
    intro t
    have : θ₀ + ((2 * t + 1 : ℕ) : ℝ) * (Real.pi + δ) =
        (θ₀ + Real.pi + (2 * t + 1 : ℝ) * δ) + (t : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  -- Core interior signs:
  -- 1) Even j = 2*t with 1 ≤ t ≤ h - 1: c = true
  have hc_even_mid : ∀ (t : ℕ) (_ht1 : 1 ≤ t) (_hth : t ≤ h - 1),
      c ⟨2 * t, by omega⟩ = true := by
    intro t ht1 hth
    apply hpos
    dsimp only
    rw [heven_sin]
    apply sin_pos_of_Ioo
    · have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith
    · have : (2 * t : ℝ) ≤ (n : ℝ) - 3 := by
        have : 2 * t + 3 ≤ n := by omega
        have : ((2 * t + 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith
  -- 2) Odd j = 2*t + 1 for ALL 0 ≤ t ≤ h - 1: c = false!
  have hc_odd : ∀ (t : ℕ) (_hth : t < h),
      c ⟨2 * t + 1, by omega⟩ = false := by
    intro t hth
    apply hneg
    dsimp only
    rw [hodd_sin]
    apply sin_neg_of_Ioo
    · have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      nlinarith
    · have : (2 * t + 1 : ℝ) ≤ (n : ℝ) - 2 := by
        have : 2 * t + 3 ≤ n := by omega
        have : ((2 * t + 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith
  -- 3) At j = 0 when 0 < θ₀: c 0 = true
  have hc_zero_pos : 0 < θ₀ → c ⟨0, by omega⟩ = true := by
    intro h0
    apply hpos
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply sin_pos_of_Ioo h0
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    nlinarith
  -- 4) At j = 2h when θ₀ = 0: c (2h) = true
  have hc_last_zero : θ₀ = 0 → c ⟨2 * h, by omega⟩ = true := by
    intro h0
    apply hpos
    dsimp only
    rw [heven_sin, h0, zero_add]
    apply sin_pos_of_Ioo
    · have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith
    · have : (2 * h : ℝ) = (n : ℝ) - 1 := by
        have : ((2 * h + 1 : ℕ) : ℝ) = (n : ℝ) := rfl
        push_cast at this; linarith
      nlinarith
  let S := Finset.univ.filter fun j : Fin n =>
    c j = true ∧ c ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = false
  change S.card = h
  have hcase_true (h0 : c ⟨0, by omega⟩ = true) : S.card = h := by
    have hEq : S = (Finset.range h).image (fun t => ⟨2 * t % n, Nat.mod_lt _ (by omega)⟩) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hj1, hj2⟩
        by_cases hodd : j.val % 2 = 1
        · have ht : j.val / 2 < h := by have := j.isLt; omega
          have heq : j = ⟨2 * (j.val / 2) + 1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hc_odd (j.val / 2) ht] at hj1
          exact (Bool.false_ne_true hj1).elim
        · by_cases hlast : j.val = 2 * h
          · have hmod : (j.val + 1) % n = 0 := by rw [hlast]; exact Nat.mod_self n
            have hnext : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
              Fin.ext hmod
            rw [hnext, h0] at hj2
            exact (Bool.false_ne_true hj2.symm).elim
          · refine ⟨j.val / 2, by have := j.isLt; omega, Fin.ext ?_⟩
            dsimp
            rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
            omega
      · rintro ⟨t, ht, rfl⟩
        have hlt2t : 2 * t < n := by omega
        have hidx : (⟨2 * t % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2 * t, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt2t)
        have h1 : c ⟨2 * t % n, Nat.mod_lt _ (by omega)⟩ = true := by
          rw [hidx]
          by_cases ht0 : t = 0
          · subst ht0; exact h0
          · exact hc_even_mid t (by omega) (by omega)
        have hmod : (2 * t % n + 1) % n = 2 * t + 1 := by
          rw [Nat.mod_eq_of_lt hlt2t, Nat.mod_eq_of_lt (by omega)]
        have hnext : (⟨(2 * t % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2 * t + 1, by omega⟩ :=
          Fin.ext hmod
        dsimp only
        rw [hnext]
        exact ⟨h1, hc_odd t ht⟩
    rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.mp ha; omega),
      Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hb; omega)] at hv
    omega
  rcases eq_or_lt_of_le hθ0 with h0 | h0
  · have hlast := hc_last_zero h0.symm
    cases hc0 : c ⟨0, by omega⟩
    · have hEq : S = (Finset.Icc 1 h).image (fun t => ⟨2 * t % n, Nat.mod_lt _ (by omega)⟩) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨hj1, hj2⟩
          by_cases hodd : j.val % 2 = 1
          · have ht : j.val / 2 < h := by have := j.isLt; omega
            have heq : j = ⟨2 * (j.val / 2) + 1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, hc_odd (j.val / 2) ht] at hj1
            exact (Bool.false_ne_true hj1).elim
          · by_cases hz : j.val = 0
            · have heq : j = ⟨0, by omega⟩ := Fin.ext hz
              rw [heq, hc0] at hj1
              exact (Bool.false_ne_true hj1).elim
            · refine ⟨j.val / 2, ⟨by omega, by have := j.isLt; omega⟩, Fin.ext ?_⟩
              dsimp
              rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
              omega
        · rintro ⟨t, ⟨ht1, hth⟩, rfl⟩
          have hlt2t : 2 * t < n := by omega
          have hidx : (⟨2 * t % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2 * t, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hlt2t)
          by_cases hte : t = h
          · subst t
            have hmod : (2 * h % n + 1) % n = 0 := by
              rw [Nat.mod_eq_of_lt hlt2t]; exact Nat.mod_self n
            have hnext : (⟨(2 * h % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
              Fin.ext hmod
            dsimp only
            rw [hnext, hidx]
            exact ⟨hlast, hc0⟩
          · have h1 := hc_even_mid t ht1 (by omega)
            have hmod : (2 * t % n + 1) % n = 2 * t + 1 := by
              rw [Nat.mod_eq_of_lt hlt2t, Nat.mod_eq_of_lt (by omega)]
            have hnext : (⟨(2 * t % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2 * t + 1, by omega⟩ :=
              Fin.ext hmod
            dsimp only
            rw [hnext, hidx]
            exact ⟨h1, hc_odd t (by omega)⟩
      rw [hEq, Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        rw [Nat.mod_eq_of_lt (by have := (Finset.mem_Icc.mp ha).2; omega),
          Nat.mod_eq_of_lt (by have := (Finset.mem_Icc.mp hb).2; omega)] at hv
        omega
    · exact hcase_true hc0
  · exact hcase_true (hc_zero_pos h0)

private lemma cut_orbit_card_nonzero {h : ℕ} (hh : 0 < h) {w : Word (2 * h + 1)}
    (hF : F h w ≠ 0) : (cutSet h ∩ orbit w).card = h := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  have hper : per hn w = n := per_eq_n_of_F_ne_zero hh hF
  -- Write F h w = r * exp(I * θ) with r > 0 and 0 ≤ θ < 2 * π
  let r : ℝ := ‖F h w‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hF
  let α : ℝ := Complex.arg (F h w)
  let θ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
  have hα_lo : -Real.pi < α := Complex.neg_pi_lt_arg _
  have hα_hi : α ≤ Real.pi := Complex.arg_le_pi _
  have hθ_lo : 0 ≤ θ := by dsimp [θ]; split_ifs <;> linarith [Real.pi_pos]
  have hθ_hi : θ < 2 * Real.pi := by dsimp [θ]; split_ifs <;> linarith [Real.pi_pos]
  have hFw_polar : F h w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hbase := Complex.norm_mul_exp_arg_mul_I (F h w)
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) := by
      dsimp [θ]
      split_ifs
      · rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
    exact hbase.symm
  -- Shift by q = ⌊θ / (2π / n)⌋₊ using j₀ = (2 * (n - q)) % n
  let step2 : ℝ := 2 * Real.pi / (n : ℝ)
  have hstep2_pos : 0 < step2 := by dsimp [step2]; positivity
  let q : ℕ := ⌊θ / step2⌋₊
  have hq_lt : q < n := by
    have hdiv : θ / step2 < (n : ℝ) := by
      rw [div_lt_iff₀ hstep2_pos]
      dsimp [step2]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have : (n : ℝ) * (2 * Real.pi / (n : ℝ)) = 2 * Real.pi := by field_simp
      linarith
    exact (Nat.floor_lt (div_nonneg hθ_lo hstep2_pos.le)).mpr hdiv
  let θ₀ : ℝ := θ - (q : ℝ) * step2
  have hθ0_lo : 0 ≤ θ₀ := by
    dsimp [θ₀]
    have := Nat.floor_le (div_nonneg hθ_lo hstep2_pos.le)
    have := (le_div_iff₀ hstep2_pos).mp this
    linarith
  have hθ0_hi : θ₀ < step2 := by
    dsimp [θ₀]
    have := Nat.lt_floor_add_one (θ / step2)
    have := (div_lt_iff₀ hstep2_pos).mp this
    linarith
  let j₀ : ℕ := (2 * (n - q)) % n
  let w₀ : Word n := rot^[j₀] w
  have horb_eq : orbit w₀ = orbit w := orbit_eq_of_mem hn ((mem_orbit_iff hn).mpr ⟨j₀, rfl⟩)
  have hper₀ : per hn w₀ = n := by
    have h1 := card_orbit hn w₀
    rw [horb_eq, card_orbit hn w, hper] at h1
    exact h1.symm
  -- Compute F h (rot^[j] w₀) = r * exp(I * (θ₀ + j * (π + π / n)))
  have hzeta_inv : (zeta h)⁻¹ = Complex.exp ((((Real.pi + Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    unfold zeta
    rw [← Complex.exp_neg]
    have hdiff : (-(2 * Real.pi * Complex.I * (h : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) : ℂ) + (2 * Real.pi * Complex.I) =
        (((Real.pi + Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      have hn0 : (2 * (h : ℂ) + 1) ≠ 0 := by
        have : (0 : ℝ) < (2 * (h : ℝ) + 1) := by positivity
        exact_mod_cast this.ne'
      push_cast [n]
      field_simp [hn0]
      ring
    rw [← hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hFw₀ : F h w₀ = (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    dsimp only [w₀]
    rw [F_rot_iter, hFw_polar, ← mul_assoc, mul_comm (((zeta h)⁻¹) ^ j₀), mul_assoc]
    congr 1
    rw [inv_pow, zeta_pow_eq, ← Complex.exp_neg, ← Complex.exp_add]
    have hdiv_int : ∃ m : ℤ, ((h * j₀ : ℕ) : ℝ) / (n : ℝ) = (q : ℝ) / (n : ℝ) + (m : ℝ) := by
      have hcong : h * j₀ % n = q % n := by
        dsimp [j₀]
        have h1 : h * (2 * (n - q) % n) % n = (h * (2 * (n - q))) % n := Nat.mul_mod_mod _ _ _
        rw [h1]
        have h2 : h * (2 * (n - q)) = (n - 1) * (n - q) := by
          have : 2 * h = n - 1 := by omega
          calc h * (2 * (n - q)) = (2 * h) * (n - q) := by ring
            _ = (n - 1) * (n - q) := by rw [this]
        have h3 : (n - 1) * (n - q) = n * (n - q - 1) + q := by
          have h1n : 1 ≤ n := by omega
          have hqn : q ≤ n := by omega
          have h1nq : 1 ≤ n - q := by omega
          zify [h1n, hqn, h1nq]
          ring
        rw [h2, h3, Nat.mul_add_mod]
      have hqmod : q % n = q := Nat.mod_eq_of_lt hq_lt
      rw [hqmod] at hcong
      refine ⟨((h * j₀ / n : ℕ) : ℤ), ?_⟩
      have hsplit : h * j₀ = n * (h * j₀ / n) + q := by
        rw [← hcong]; exact (Nat.div_add_mod (h * j₀) n).symm
      have hsplitR : ((h * j₀ : ℕ) : ℝ) = (n : ℝ) * ((h * j₀ / n : ℕ) : ℝ) + (q : ℝ) := by
        exact_mod_cast hsplit
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hdiv : ((h * j₀ : ℕ) : ℝ) / (n : ℝ) = ((h * j₀ / n : ℕ) : ℝ) + (q : ℝ) / (n : ℝ) := by
        rw [hsplitR, add_div, mul_div_cancel_left₀ _ hn0]
      rw [hdiv, Int.cast_natCast, add_comm]
    obtain ⟨m, hm⟩ := hdiv_int
    have harg : -(2 * Real.pi * Complex.I * ((h * j₀ : ℕ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) + (θ : ℂ) * Complex.I =
        (θ₀ : ℂ) * Complex.I + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hmC : ((((h * j₀ : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) = (((q : ℝ) / (n : ℝ) + (m : ℝ) : ℝ) : ℂ) :=
        congrArg Complex.ofReal hm
      have hne : ((2 * h + 1 : ℕ) : ℝ) = (n : ℝ) := rfl
      rw [hne]
      have hL : (2 * (Real.pi : ℂ) * Complex.I * (((h * j₀ : ℕ) : ℝ) : ℂ) / ((n : ℝ) : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((((h * j₀ : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hL, hmC]
      dsimp only [θ₀, step2]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hF_im_step : ∀ j : Fin n,
      (F h (rot^[j.val] w₀)).im =
        r * Real.sin (θ₀ + (j.val : ℝ) * (Real.pi + Real.pi / (n : ℝ))) := by
    intro j
    rw [F_rot_iter, hFw₀, hzeta_inv, ← Complex.exp_nat_mul, ← mul_assoc,
      mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have harg : (j.val : ℕ) * ((((Real.pi + Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) + (θ₀ : ℂ) * Complex.I =
        (((θ₀ + (j.val : ℝ) * (Real.pi + Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.mul_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  -- Define coloring c j = colorA h (headless (rot^[j] w₀))
  let c : Fin n → Bool := fun j => colorA h (headless (rot^[j.val] w₀))
  have hc_pos : ∀ j : Fin n,
      0 < Real.sin (θ₀ + (j.val : ℝ) * (Real.pi + Real.pi / (n : ℝ))) → c j = true := by
    intro j hsin
    apply colorA_im_pos
    rw [← F_im_eq_H_im, hF_im_step j]
    exact mul_pos hr_pos hsin
  have hc_neg : ∀ j : Fin n,
      Real.sin (θ₀ + (j.val : ℝ) * (Real.pi + Real.pi / (n : ℝ))) < 0 → c j = false := by
    intro j hsin
    apply colorA_im_neg
    rw [← F_im_eq_H_im, hF_im_step j]
    exact mul_neg_of_pos_of_neg hr_pos hsin
  have htrans := angle_step_transitions hh θ₀ hθ0_lo hθ0_hi c hc_pos hc_neg
  have hbij : (cutSet h ∩ orbit w₀).card = (Finset.univ.filter fun j : Fin n =>
      c j = true ∧ c ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ = false).card := by
    symm
    apply Finset.card_bij (fun j _ => rot^[(j.val + 1) % n] w₀)
    · intro j hj
      obtain ⟨hc1, hc2⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        (mem_orbit_iff hn).mpr ⟨(j.val + 1) % n, rfl⟩⟩
      · have hrot : rot^[(j.val + 1) % n] w₀ = rot (rot^[j.val] w₀) := by
          rw [← Function.iterate_succ_apply' rot, rot_iter_mod hn (j.val + 1) w₀]
        rw [hrot, lastless_rot]
        exact hc1
      · exact hc2
    · intro j₁ _ j₂ _ heq
      have hlt1 : (j₁.val + 1) % n < per hn w₀ := by rw [hper₀]; exact Nat.mod_lt _ hn
      have hlt2 : (j₂.val + 1) % n < per hn w₀ := by rw [hper₀]; exact Nat.mod_lt _ hn
      have h1 := (rot_iter_eq_iff hn w₀ hlt1 hlt2).mp heq
      apply Fin.ext
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      by_cases a1 : j₁.val + 1 < n <;> by_cases a2 : j₂.val + 1 < n
      · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h1; omega
      · have : j₂.val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt a1, this, Nat.mod_self] at h1; omega
      · have : j₁.val + 1 = n := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt a2] at h1; omega
      · omega
    · intro u hu
      obtain ⟨huC, huO⟩ := Finset.mem_inter.mp hu
      obtain ⟨hlu, hhu⟩ := (Finset.mem_filter.mp huC).2
      rw [orbit_eq_range_per hn w₀, hper₀] at huO
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp huO
      have hklt : k < n := Finset.mem_range.mp hk
      let j : Fin n := ⟨(k + n - 1) % n, Nat.mod_lt _ hn⟩
      have hjnext : (j.val + 1) % n = k := by
        dsimp [j]
        by_cases hk0 : k = 0
        · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k - 1 < n), show k - 1 + 1 = k by omega,
            Nat.mod_eq_of_lt hklt]
      have hrot : rot (rot^[j.val] w₀) = rot^[k] w₀ := by
        rw [← Function.iterate_succ_apply' rot, rot_iter_mod hn (j.val + 1) w₀, hjnext]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by rw [hjnext]⟩
      · dsimp only [c]
        rw [← lastless_rot, hrot]
        exact hlu
      · dsimp only [c]
        rw [hjnext]
        exact hhu
  rw [← horb_eq, hbij]
  exact htrans

private lemma cut_orbit_card_zero {h : ℕ} (hh : 0 < h) {w : Word (2 * h + 1)}
    (hF : F h w = 0) : (cutSet h ∩ orbit w).card = ((orbit w).card - 1) / 2 := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  let r := orbitRep n w
  have hr_mem : r ∈ orbit w := orbitRep_mem hn w
  have horb_eq : orbit r = orbit w := orbit_eq_of_mem hn hr_mem
  have hrep_r : orbitRep n r = r := orbitRep_eq_of_mem hn hr_mem
  have hFr : F h r = 0 := by
    obtain ⟨j, hj⟩ := (mem_orbit_iff hn).mp hr_mem
    rw [← hj, F_rot_iter, hF, mul_zero]
  let k := per hn r
  have hk_pos : 0 < k := per_pos hn r
  have hk_odd : Odd k := (Nat.odd_iff.mpr (by omega : n % 2 = 1)).of_dvd_nat (per_dvd_n hn r)
  rw [← horb_eq, card_orbit hn r]
  have hpos_j : ∀ j < k, posInOrbit hn (rot^[j] r) = j := by
    intro j hj
    have hrep : orbitRep n (rot^[j] r) = r :=
      (orbitRep_eq_of_mem hn ((mem_orbit_iff hn).mpr ⟨j, rfl⟩)).trans hrep_r
    have h1 := posInOrbit_spec hn (rot^[j] r)
    rw [hrep] at h1
    have hlt := posInOrbit_lt_per hn (rot^[j] r)
    rw [hrep] at hlt
    exact (rot_iter_eq_iff hn r hlt hj).mp h1
  have hcolor_j : ∀ j < k, colorA h (lastless (rot^[j] r)) = decide (j % 2 = 1) := by
    intro j hj
    have hFj : F h (rot^[j] r) = 0 := by rw [F_rot_iter, hFr, mul_zero]
    have hspec := zeroWord_of_F_eq_zero hFj
    unfold colorA
    rw [if_pos hspec.1, ← hspec.2.2.1, hpos_j j hj]
  have hcard : (cutSet h ∩ orbit r).card = ((Finset.range k).filter fun j => j % 2 = 1 ∧ (j + 1) % k % 2 = 0).card := by
    apply Finset.card_bij (fun u _ => posInOrbit hn u)
    · intro u hu
      obtain ⟨huC, huO⟩ := Finset.mem_inter.mp hu
      obtain ⟨hlu, hhu⟩ := (Finset.mem_filter.mp huC).2
      have hrep : orbitRep n u = r := (orbitRep_eq_of_mem hn huO).trans hrep_r
      have hjlt : posInOrbit hn u < k := by
        have hlt := posInOrbit_lt_per hn u
        rwa [hrep] at hlt
      have hu_eq : u = rot^[posInOrbit hn u] r := by
        have hsp := posInOrbit_spec hn u
        rw [hrep] at hsp
        exact hsp.symm
      have hrot_u : rot u = rot^[(posInOrbit hn u + 1) % k] r := by
        have h1 := posInOrbit_spec hn (rot u)
        have hrep2 : orbitRep n (rot u) = r :=
          (orbitRep_eq_of_mem hn ((mem_orbit_iff hn).mpr ⟨1, rfl⟩)).trans hrep
        have hpr := posInOrbit_rot hn u
        rw [hrep] at hpr
        rw [hrep2, hpr] at h1
        exact h1.symm
      rw [hu_eq, hcolor_j _ hjlt] at hlu
      rw [← lastless_rot, hrot_u, hcolor_j _ (Nat.mod_lt _ hk_pos)] at hhu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt,
        of_decide_eq_true hlu, by simp at hhu; omega⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hr1 : orbitRep n u₁ = r := (orbitRep_eq_of_mem hn (Finset.mem_inter.mp hu₁).2).trans hrep_r
      have hr2 : orbitRep n u₂ = r := (orbitRep_eq_of_mem hn (Finset.mem_inter.mp hu₂).2).trans hrep_r
      have h1 := posInOrbit_spec hn u₁
      have h2 := posInOrbit_spec hn u₂
      rw [hr1, heq] at h1
      rw [hr2] at h2
      exact h1.symm.trans h2
    · intro j hj
      obtain ⟨hjr, hj1, hj2⟩ := Finset.mem_filter.mp hj
      have hjlt : j < k := Finset.mem_range.mp hjr
      have hrot_j : rot (rot^[j] r) = rot^[(j + 1) % k] r := by
        rw [← Function.iterate_succ_apply' rot j r]
        by_cases hlt : j + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : j + 1 = k := by omega
          change rot^[j + 1] r = rot^[(j + 1) % k] r
          rw [heq, Nat.mod_self]
          exact rot_pow_per hn r
      refine ⟨rot^[j] r, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        (mem_orbit_iff hn).mpr ⟨j, rfl⟩⟩, hpos_j j hjlt⟩
      · rw [hcolor_j j hjlt]; exact decide_eq_true hj1
      · rw [← lastless_rot, hrot_j, hcolor_j _ (Nat.mod_lt _ hk_pos)]
        simp [hj2]
  rw [hcard]
  obtain ⟨m, hkm⟩ := hk_odd
  have hfilt : (Finset.range k).filter (fun j => j % 2 = 1 ∧ (j + 1) % k % 2 = 0) =
      (Finset.range m).image (fun t => 2 * t + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjlt, hj1, _⟩
      exact ⟨j / 2, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : 2 * t + 1 + 1 < k)]
      omega
  rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
  · change m = (k - 1) / 2; omega
  · intro a _ b _ heq; dsimp at heq; omega

private lemma fourierIndep_card (h : ℕ) (hh : 0 < h) :
    (fourierIndep h).card = 1 + ∑ C ∈ Orbits (2 * h + 1), (C.card - 1) / 2 := by
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  rw [fourierIndep, Finset.card_insert_of_notMem (const1_notMem_cutSet hh),
    add_comm, card_eq_sum_orbits hn (cutSet h)]
  congr 1
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC
  by_cases hF : F h w = 0
  · exact cut_orbit_card_zero hh hF
  · rw [cut_orbit_card_nonzero hh hF, card_orbit hn w, per_eq_n_of_F_ne_zero hh hF]
    omega

end DeBruijnOddHalf

theorem OMA.solution : OMA.R_oeis_a006946_R2_H2_R2.H1 := by
  intro h hh
  let n := 2 * h + 1
  have hn : 0 < n := by omega
  let T := DeBruijnOddHalf.fourierIndep h
  have hT_ind : isIndependent T := DeBruijnOddHalf.fourierIndep_isIndependent hh
  have hT_card : T.card = 1 + ∑ C ∈ DeBruijnOddHalf.Orbits n, (C.card - 1) / 2 :=
    DeBruijnOddHalf.fourierIndep_card h hh
  have hle_ind : T.card ≤ indepNum n := le_independence hT_ind
  have hge_ind : indepNum n ≤ T.card := by
    rw [hT_card]
    exact DeBruijnOddHalf.indepNum_le_orbits h hh
  have hind_eq : indepNum (2 * h + 1) = T.card := le_antisymm hge_ind hle_ind
  have hodd_card : Odd T.card := by
    rw [hT_card]
    obtain ⟨m, hm⟩ := DeBruijnOddHalf.sum_half_orbits_even h
    exact ⟨m, by rw [hm]; omega⟩
  let Tlo := T.filter fun w => DeBruijnOddHalf.wt w ≤ h
  let Thi := T.filter fun w => h < DeBruijnOddHalf.wt w
  have hunion : T = Tlo ∪ Thi := by
    ext w
    simp only [Tlo, Thi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw
      by_cases hle : DeBruijnOddHalf.wt w ≤ h
      · exact Or.inl ⟨hw, hle⟩
      · exact Or.inr ⟨hw, by omega⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint Tlo Thi := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hsum : Tlo.card + Thi.card = T.card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
  obtain ⟨m, hm⟩ := hodd_card
  by_cases hcmp : Thi.card ≤ Tlo.card
  · refine ⟨Tlo, ?_, ?_, ?_⟩
    · intro w hw
      exact (Finset.mem_filter.mp hw).2
    · intro u hu v hv
      exact hT_ind u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
    · omega
  · refine ⟨Thi.image DeBruijnOddHalf.flip, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hwf := DeBruijnOddHalf.wt_flip u
      have hu_hi := (Finset.mem_filter.mp hu).2
      change DeBruijnOddHalf.wt (DeBruijnOddHalf.flip u) ≤ h
      omega
    · apply DeBruijnOddHalf.isIndependent_image_flip
      intro u hu v hv
      exact hT_ind u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
    · rw [Finset.card_image_of_injective Thi DeBruijnOddHalf.flip_inj]
      omega

