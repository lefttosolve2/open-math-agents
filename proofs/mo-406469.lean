import OMAStatements.S_mo_406469

namespace OMA.S_mo_406469.Aux

open OMA.S_mo_406469
open scoped BigOperators

lemma displacement_injective : Function.Injective displacement := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [displacement]

lemma position_zero {n : ℕ} (w : Fin n → Fin 4) : position w 0 = (0, 0) := by
  simp [position]
  rfl

lemma position_succ {n : ℕ} (w : Fin n → Fin 4) {t : ℕ} (ht : t < n) :
    position w (t + 1) = position w t + displacement (w ⟨t, ht⟩) := by
  unfold position
  have hfilter : Finset.univ.filter (fun j : Fin n => j.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin n => j.val < t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  · rw [add_comm]
  · simp

lemma position_cons_zero {r : ℕ} (j : Fin 4) (u : Fin r → Fin 4) :
    position (Fin.cons j u) 0 = (0, 0) := position_zero _

lemma position_cons_succ {r : ℕ} (j : Fin 4) (u : Fin r → Fin 4) (k : ℕ) :
    position (Fin.cons j u) (k + 1) = displacement j + position u k := by
  unfold position
  have hfilter : Finset.univ.filter (fun i : Fin (r + 1) => i.val < k + 1) =
      insert 0 ((Finset.univ.filter (fun i : Fin r => i.val < k)).image Fin.succ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    cases i using Fin.cases with
    | zero => simp
    | succ i' =>
      simp only [Fin.succ_ne_zero, false_or, Fin.val_succ, add_lt_add_iff_right]
      constructor
      · intro h; exact ⟨i', h, rfl⟩
      · rintro ⟨i', hi', h⟩; cases Fin.succ_injective _ h; exact hi'
  rw [hfilter, Finset.sum_insert]
  · rw [Finset.sum_image]
    · simp [Fin.cons_zero, Fin.cons_succ]
    · intro a _ b _ hab; exact Fin.succ_injective _ hab
  · simp

def posFrom (p : Point) {r : ℕ} (u : Fin r → Fin 4) (k : ℕ) : Point :=
  p + position u k

def seenFrom (p : Point) (visited : Finset Point) {r : ℕ} (u : Fin r → Fin 4) (k : ℕ) :
    Finset Point :=
  visited ∪ (Finset.range k).image (fun i => posFrom p u (i + 1))

noncomputable def validExts (r : ℕ) (p : Point) (visited : Finset Point) :
    Finset (Fin r → Fin 4) := by
  classical
  exact Finset.univ.filter fun u => ∀ k : Fin r, posFrom p u (k.val + 1) ∉ seenFrom p visited u k.val

noncomputable def marblesFrom (N r t : ℕ) (p : Point) (marbles : Finset Point)
    (u : Fin r → Fin 4) : Finset Point :=
  marbles ∪ ((Finset.range r).filter (fun k => N ∣ t + k + 1)).image (fun k => posFrom p u (k + 1))

def weightFrom (kinetic : Bool) {r : ℕ} (p : Point) (visited : Finset Point)
    (u : Fin r → Fin 4) : ℚ :=
  ∏ k ∈ Finset.range r, stepWeight kinetic (options (posFrom p u k) (seenFrom p visited u k))

lemma point_add_zero_pair (q : Point) : q + (0, 0) = q := by
  change q + 0 = q
  exact add_zero q

lemma point_zero_pair_add (q : Point) : (0, 0) + q = q := by
  change 0 + q = q
  exact zero_add q

lemma posFrom_cons_zero {r : ℕ} (p : Point) (j : Fin 4) (u : Fin r → Fin 4) :
    posFrom p (Fin.cons j u) 0 = p := by
  simp only [posFrom, position_zero, point_add_zero_pair]

lemma posFrom_cons_succ {r : ℕ} (p : Point) (j : Fin 4) (u : Fin r → Fin 4) (k : ℕ) :
    posFrom p (Fin.cons j u) (k + 1) = posFrom (p + displacement j) u k := by
  simp only [posFrom, position_cons_succ]
  abel

lemma posFrom_zero {r : ℕ} (p : Point) (u : Fin r → Fin 4) :
    posFrom p u 0 = p := by
  simp only [posFrom, position_zero, point_add_zero_pair]

lemma seenFrom_cons_zero {r : ℕ} (p : Point) (visited : Finset Point) (j : Fin 4)
    (u : Fin r → Fin 4) :
    seenFrom p visited (Fin.cons j u) 0 = visited := by
  simp [seenFrom]

lemma seenFrom_cons_succ {r : ℕ} (p : Point) (visited : Finset Point) (j : Fin 4)
    (u : Fin r → Fin 4) (k : ℕ) :
    seenFrom p visited (Fin.cons j u) (k + 1) =
      seenFrom (p + displacement j) (insert (p + displacement j) visited) u k := by
  classical
  ext x
  simp only [seenFrom, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro (hx | ⟨i, hi, rfl⟩)
    · left; right; exact hx
    · cases i with
      | zero =>
        left; left
        rw [posFrom_cons_succ, posFrom_zero]
      | succ i' =>
        right; refine ⟨i', Nat.lt_of_succ_lt_succ hi, ?_⟩
        rw [posFrom_cons_succ]
  · rintro ((rfl | hx) | ⟨i, hi, rfl⟩)
    · right; refine ⟨0, Nat.succ_pos _, ?_⟩
      rw [posFrom_cons_succ, posFrom_zero]
    · left; exact hx
    · right; refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      rw [posFrom_cons_succ]

lemma mem_options_iff {p v : Point} {visited : Finset Point} :
    v ∈ options p visited ↔ (∃ j : Fin 4, p + displacement j = v) ∧ v ∉ visited := by
  simp [options]

lemma mem_validExts_cons {r : ℕ} (p : Point) (visited : Finset Point) (j : Fin 4)
    (u : Fin r → Fin 4) :
    Fin.cons j u ∈ validExts (r + 1) p visited ↔
      (p + displacement j) ∈ options p visited ∧
        u ∈ validExts r (p + displacement j) (insert (p + displacement j) visited) := by
  classical
  simp only [validExts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    constructor
    · have h0 := h 0
      change posFrom p (Fin.cons j u) (0 + 1) ∉ seenFrom p visited (Fin.cons j u) 0 at h0
      rw [posFrom_cons_succ, posFrom_zero, seenFrom_cons_zero] at h0
      rw [mem_options_iff]
      exact ⟨⟨j, rfl⟩, h0⟩
    · intro k
      have hk := h k.succ
      simpa only [Fin.val_succ, posFrom_cons_succ, seenFrom_cons_succ] using hk
  · rintro ⟨hj, hu⟩ k
    cases k using Fin.cases with
    | zero =>
      rw [mem_options_iff] at hj
      change posFrom p (Fin.cons j u) (0 + 1) ∉ seenFrom p visited (Fin.cons j u) 0
      rw [posFrom_cons_succ, posFrom_zero, seenFrom_cons_zero]
      exact hj.2
    | succ k' =>
      simpa only [Fin.val_succ, posFrom_cons_succ, seenFrom_cons_succ] using hu k'

lemma marblesFrom_cons {N r t : ℕ} (p : Point) (marbles : Finset Point) (j : Fin 4)
    (u : Fin r → Fin 4) :
    marblesFrom N (r + 1) t p marbles (Fin.cons j u) =
      marblesFrom N r (t + 1) (p + displacement j)
        (if N ∣ t + 1 then insert (p + displacement j) marbles else marbles) u := by
  classical
  ext x
  simp only [marblesFrom, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (hx | ⟨k, ⟨hk, hdvd⟩, rfl⟩)
    · left; split_ifs <;> simp [hx]
    · cases k with
      | zero =>
        left
        have hd : N ∣ t + 1 := by simpa using hdvd
        rw [if_pos hd, posFrom_cons_succ, posFrom_zero]
        exact Finset.mem_insert_self _ _
      | succ k' =>
        right
        refine ⟨k', ⟨Nat.lt_of_succ_lt_succ hk, ?_⟩, ?_⟩
        · rwa [show t + 1 + k' + 1 = t + (k' + 1) + 1 by omega]
        · rw [posFrom_cons_succ]
  · rintro (hx | ⟨k, ⟨hk, hdvd⟩, rfl⟩)
    · split_ifs at hx with hd
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · right; refine ⟨0, ⟨Nat.succ_pos _, by simpa using hd⟩, ?_⟩
          rw [posFrom_cons_succ, posFrom_zero]
        · left; exact hx'
      · left; exact hx
    · right
      refine ⟨k + 1, ⟨Nat.succ_lt_succ hk, ?_⟩, ?_⟩
      · rwa [show t + (k + 1) + 1 = t + 1 + k + 1 by omega]
      · rw [posFrom_cons_succ]

lemma weightFrom_cons {r : ℕ} (kinetic : Bool) (p : Point) (visited : Finset Point)
    (j : Fin 4) (u : Fin r → Fin 4) :
    weightFrom kinetic p visited (Fin.cons j u) =
      stepWeight kinetic (options p visited) *
        weightFrom kinetic (p + displacement j) (insert (p + displacement j) visited) u := by
  unfold weightFrom
  rw [Finset.prod_range_succ']
  simp only [posFrom_cons_zero, seenFrom_cons_zero, posFrom_cons_succ, seenFrom_cons_succ, mul_comm]

lemma totals_eq_sum :
    ∀ (N : ℕ) (kinetic : Bool) (r t : ℕ) (p : Point) (visited marbles : Finset Point),
      totals N kinetic r t p visited marbles =
        (∑ u ∈ validExts r p visited, weightFrom kinetic p visited u,
         ∑ u ∈ validExts r p visited,
           weightFrom kinetic p visited u * (longestLine (marblesFrom N r t p marbles u) : ℚ)) := by
  intro N kinetic r
  induction r with
  | zero =>
    intro t p visited marbles
    have hvalid : validExts 0 p visited = {Fin.elim0} := by
      ext u
      simp only [validExts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _ k; exact Fin.elim0 k
    have hmarbles : marblesFrom N 0 t p marbles Fin.elim0 = marbles := by
      simp [marblesFrom]
    have hweight : weightFrom kinetic p visited Fin.elim0 = 1 := by
      simp [weightFrom]
    simp [totals, hvalid, hmarbles, hweight]
  | succ r ih =>
    intro t p visited marbles
    change (let next := options p visited
      ∑ v ∈ next,
        let newMarbles := if N ∣ t + 1 then insert v marbles else marbles
        let sub := totals N kinetic r (t + 1) v (insert v visited) newMarbles
        let q := stepWeight kinetic next
        (q * sub.1, q * sub.2)) = _
    dsimp only
    let next := options p visited
    let q := stepWeight kinetic next
    have h_pair_sum :
        ∀ (S : Finset Point) (f g : Point → ℚ),
          ∑ v ∈ S, (f v, g v) = (∑ v ∈ S, f v, ∑ v ∈ S, g v) := by
      intro S f g
      induction S using Finset.induction_on with
      | empty => simp; rfl
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, ihs, Finset.sum_insert ha, Finset.sum_insert ha]
        rfl
    rw [h_pair_sum]
    have h1 : ∀ v ∈ next,
        q * (totals N kinetic r (t + 1) v (insert v visited)
          (if N ∣ t + 1 then insert v marbles else marbles)).1 =
          ∑ u' ∈ validExts r v (insert v visited),
            q * weightFrom kinetic v (insert v visited) u' := by
      intro v _
      rw [ih (t + 1) v (insert v visited) (if N ∣ t + 1 then insert v marbles else marbles)]
      rw [Finset.mul_sum]
    have h2 : ∀ v ∈ next,
        q * (totals N kinetic r (t + 1) v (insert v visited)
          (if N ∣ t + 1 then insert v marbles else marbles)).2 =
          ∑ u' ∈ validExts r v (insert v visited),
            (q * weightFrom kinetic v (insert v visited) u') *
              (longestLine (marblesFrom N r (t + 1) v
                (if N ∣ t + 1 then insert v marbles else marbles) u') : ℚ) := by
      intro v _
      rw [ih (t + 1) v (insert v visited) (if N ∣ t + 1 then insert v marbles else marbles)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have h_bij_sum : ∀ (F : (Fin (r + 1) → Fin 4) → ℚ)
        (G : Point → (Fin r → Fin 4) → ℚ),
        (∀ v (hv : v ∈ next) u', u' ∈ validExts r v (insert v visited) →
          ∀ j : Fin 4, p + displacement j = v → G v u' = F (Fin.cons j u')) →
        (∑ v ∈ next, ∑ u' ∈ validExts r v (insert v visited), G v u') =
          ∑ u ∈ validExts (r + 1) p visited, F u := by
      intro F G hFG
      rw [← Finset.sum_attach (s := next) (f := fun v => ∑ u' ∈ validExts r v (insert v visited), G v u')]
      rw [Finset.sum_sigma' (s := next.attach)
          (t := fun v => validExts r v.1 (insert v.1 visited))
          (f := fun v u' => G v.1 u')]
      refine Finset.sum_bij
        (fun x _ => Fin.cons (Classical.choose (mem_options_iff.mp x.1.2).1) x.2)
        ?_ ?_ ?_ ?_
      · rintro ⟨⟨v, hv⟩, u'⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_attach, true_and] at hx
        have hj := Classical.choose_spec (mem_options_iff.mp hv).1
        rw [mem_validExts_cons, hj]
        exact ⟨hv, hx⟩
      · rintro ⟨⟨v₁, hv₁⟩, u₁⟩ _ ⟨⟨v₂, hv₂⟩, u₂⟩ _ heq
        have hj₁ := Classical.choose_spec (mem_options_iff.mp hv₁).1
        have hj₂ := Classical.choose_spec (mem_options_iff.mp hv₂).1
        have hhead : Classical.choose (mem_options_iff.mp hv₁).1 =
            Classical.choose (mem_options_iff.mp hv₂).1 := by
          have := congr_fun heq 0
          simpa [Fin.cons_zero] using this
        have hv_eq : v₁ = v₂ := by rw [← hj₁, ← hj₂, hhead]
        have hu_eq : u₁ = u₂ := by
          funext i
          have := congr_fun heq i.succ
          simpa [Fin.cons_succ] using this
        subst hv_eq; subst hu_eq; rfl
      · intro u hu
        let j := u 0
        let u' : Fin r → Fin 4 := fun i => u i.succ
        have hu_eq : Fin.cons j u' = u := by
          funext i
          cases i using Fin.cases with
          | zero => simp [j]
          | succ k => simp [u']
        rw [← hu_eq, mem_validExts_cons] at hu
        have hv : p + displacement j ∈ next := hu.1
        have hj' : Classical.choose (mem_options_iff.mp hv).1 = j := by
          apply displacement_injective
          have hspec := Classical.choose_spec (mem_options_iff.mp hv).1
          exact add_left_cancel hspec
        refine ⟨⟨⟨p + displacement j, hv⟩, u'⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_attach, true_and]
          exact hu.2
        · dsimp only
          rw [hj', hu_eq]
      · rintro ⟨⟨v, hv⟩, u'⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_attach, true_and] at hx
        have hj := Classical.choose_spec (mem_options_iff.mp hv).1
        exact hFG v hv u' hx _ hj
    ext
    · exact h_bij_sum (weightFrom kinetic p visited)
        (fun v u' => q * weightFrom kinetic v (insert v visited) u')
        (fun v _ u' _ j hj => by rw [weightFrom_cons, hj])
    · exact h_bij_sum
        (fun u => weightFrom kinetic p visited u * (longestLine (marblesFrom N (r + 1) t p marbles u) : ℚ))
        (fun v u' => (q * weightFrom kinetic v (insert v visited) u') *
          (longestLine (marblesFrom N r (t + 1) v
            (if N ∣ t + 1 then insert v marbles else marbles) u') : ℚ))
        (fun v _ u' _ j hj => by rw [weightFrom_cons, marblesFrom_cons, hj])

lemma posFrom_origin {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) :
    posFrom (0, 0) w k = position w k := by
  simp only [posFrom, point_zero_pair_add]

lemma seenFrom_origin {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) :
    seenFrom (0, 0) {(0, 0)} w k = seen w k := by
  ext x
  simp only [seenFrom, seen, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, posFrom_origin]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨0, Nat.succ_pos _, position_zero w⟩
    · exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    cases i with
    | zero => left; exact position_zero w
    | succ i' => right; exact ⟨i', Nat.lt_of_succ_lt_succ hi, rfl⟩

lemma validExts_eq_completedWalks (n : ℕ) :
    validExts n (0, 0) {(0, 0)} = completedWalks n := by
  ext w
  simp only [validExts, completedWalks, Finset.mem_filter, Finset.mem_univ, true_and,
    posFrom_origin, seenFrom_origin]
  constructor
  · intro h a b hab
    have aux : ∀ x y : Fin (n + 1), position w x.val = position w y.val → x.val < y.val → False := by
      intro x y hxy hlt
      obtain ⟨k, hk⟩ : ∃ k : ℕ, y.val = k + 1 := ⟨y.val - 1, by omega⟩
      have hk_lt : k < n := by omega
      have hx_mem : position w x.val ∈ seen w k := by
        simp only [seen, Finset.mem_image, Finset.mem_range]
        exact ⟨x.val, by omega, rfl⟩
      rw [hxy, hk] at hx_mem
      exact h ⟨k, hk_lt⟩ hx_mem
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact False.elim (aux a b hab hlt)
    · exact Fin.ext heq
    · exact False.elim (aux b a hab.symm hgt)
  · intro hinj k hmem
    simp only [seen, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with ⟨i, hi, hieq⟩
    have hi_lt : i < n + 1 := by omega
    have hk_lt : k.val + 1 < n + 1 := by omega
    have heq : (⟨i, hi_lt⟩ : Fin (n + 1)) = ⟨k.val + 1, hk_lt⟩ := hinj hieq
    simp only [Fin.ext_iff] at heq
    omega

lemma weightFrom_origin {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4) :
    weightFrom kinetic (0, 0) {(0, 0)} w = walkWeight kinetic w := by
  simp [weightFrom, walkWeight, posFrom_origin, seenFrom_origin]

lemma marblesFrom_origin {N K : ℕ} (hN : 0 < N) (w : Fin (N * K) → Fin 4) :
    marblesFrom N (N * K) 0 (0, 0) ∅ w = marbleSet w N K := by
  ext x
  simp only [marblesFrom, marbleSet, Finset.empty_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, zero_add, posFrom_origin]
  constructor
  · rintro ⟨k, ⟨hk, ⟨j, hj⟩⟩, rfl⟩
    have hj_pos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp at hj
      · exact hj0
    refine ⟨j - 1, ?_, ?_⟩
    · have hle : j * N ≤ K * N := by
        calc j * N = N * j := Nat.mul_comm j N
          _ = k + 1 := hj.symm
          _ ≤ N * K := hk
          _ = K * N := Nat.mul_comm N K
      have hj_le : j ≤ K := Nat.le_of_mul_le_mul_right hle hN
      omega
    · have h1 : (j - 1 + 1) * N = k + 1 := by
        rw [Nat.sub_add_cancel hj_pos, mul_comm, hj]
      rw [h1]
  · rintro ⟨j, hj, rfl⟩
    have hpos : 0 < (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
    refine ⟨(j + 1) * N - 1, ⟨?_, ?_⟩, ?_⟩
    · have hle : (j + 1) * N ≤ K * N := Nat.mul_le_mul_right N hj
      rw [Nat.mul_comm N K]
      omega
    · rw [Nat.sub_add_cancel hpos]
      exact dvd_mul_left N (j + 1)
    · rw [Nat.sub_add_cancel hpos]

lemma walkWeight_pos {n : ℕ} (kinetic : Bool) (w : Fin n → Fin 4) (hw : w ∈ completedWalks n) :
    0 < walkWeight kinetic w := by
  unfold walkWeight
  apply Finset.prod_pos
  intro t ht
  rw [Finset.mem_range] at ht
  have hmem : position w (t + 1) ∈ options (position w t) (seen w t) := by
    rw [mem_options_iff]
    constructor
    · refine ⟨w ⟨t, ht⟩, ?_⟩
      exact (position_succ w ht).symm
    · intro hseen
      simp only [seen, Finset.mem_image, Finset.mem_range] at hseen
      rcases hseen with ⟨i, hi, hieq⟩
      simp only [completedWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have heq : (⟨i, by omega⟩ : Fin (n + 1)) = ⟨t + 1, by omega⟩ := hw hieq
      simp only [Fin.ext_iff] at heq
      omega
  have hcard : 0 < (options (position w t) (seen w t)).card := Finset.card_pos.mpr ⟨_, hmem⟩
  cases kinetic <;> simp [stepWeight, hcard]

lemma completedWalks_nonempty (n : ℕ) : (completedWalks n).Nonempty := by
  let w₀ : Fin n → Fin 4 := fun _ => 0
  refine ⟨w₀, ?_⟩
  simp only [completedWalks, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpos : ∀ t : ℕ, t ≤ n → position w₀ t = ((t : ℤ), 0) := by
    intro t
    induction t with
    | zero => intro _; simp [position_zero]
    | succ t iht =>
      intro ht
      rw [position_succ w₀ (by omega), iht (by omega)]
      simp [w₀, displacement]
  intro a b hab
  have hab' : position w₀ a.val = position w₀ b.val := hab
  rw [hpos a.val (by omega), hpos b.val (by omega)] at hab'
  have := congr_arg Prod.fst hab'
  exact Fin.ext (by omega)

end OMA.S_mo_406469.Aux

theorem OMA.solution : type_of% @OMA.S_mo_406469.main := by
  intro N K hN hK kinetic
  dsimp only
  rw [OMA.S_mo_406469.Aux.totals_eq_sum]
  rw [OMA.S_mo_406469.Aux.validExts_eq_completedWalks]
  have h1 : (∑ u ∈ OMA.S_mo_406469.completedWalks (N * K),
      OMA.S_mo_406469.Aux.weightFrom kinetic (0, 0) {(0, 0)} u) =
      ∑ w ∈ OMA.S_mo_406469.completedWalks (N * K), OMA.S_mo_406469.walkWeight kinetic w := by
    refine Finset.sum_congr rfl fun w _ => OMA.S_mo_406469.Aux.weightFrom_origin kinetic w
  have h2 : (∑ u ∈ OMA.S_mo_406469.completedWalks (N * K),
      OMA.S_mo_406469.Aux.weightFrom kinetic (0, 0) {(0, 0)} u *
        (OMA.S_mo_406469.longestLine
          (OMA.S_mo_406469.Aux.marblesFrom N (N * K) 0 (0, 0) ∅ u) : ℚ)) =
      ∑ w ∈ OMA.S_mo_406469.completedWalks (N * K),
        OMA.S_mo_406469.walkWeight kinetic w *
          (OMA.S_mo_406469.longestLine (OMA.S_mo_406469.marbleSet w N K) : ℚ) := by
    refine Finset.sum_congr rfl fun w _ => by
      rw [OMA.S_mo_406469.Aux.weightFrom_origin, OMA.S_mo_406469.Aux.marblesFrom_origin hN]
  rw [h1, h2]
  refine ⟨?_, rfl, rfl⟩
  exact Finset.sum_pos
    (fun w hw => OMA.S_mo_406469.Aux.walkWeight_pos kinetic w hw)
    (OMA.S_mo_406469.Aux.completedWalks_nonempty (N * K))
