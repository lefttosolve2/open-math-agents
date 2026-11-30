import OMAStatements.S_mo_358849

/-!
Minimum arbitrary swaps to group a word, and a polynomial-size reduction from the
prescribed-target token swapping problem to free-order grouping.
-/

namespace MO358849

open OMA.S_mo_358849

section Section1

def permOf {I : Type*} [DecidableEq I] : List (I × I) → Equiv.Perm I
  | [] => Equiv.refl I
  | (a, b) :: xs => (permOf xs).trans (Equiv.swap a b)

lemma permOf_nil {I : Type*} [DecidableEq I] :
    permOf ([] : List (I × I)) = Equiv.refl I := rfl

lemma permOf_cons {I : Type*} [DecidableEq I] (a b : I) (xs : List (I × I)) :
    permOf ((a, b) :: xs) = (permOf xs).trans (Equiv.swap a b) := rfl

lemma Exec_eq_comp_permOf {I C : Type*} [DecidableEq I] (s : I → C) (p : List (I × I)) :
    Exec s p = s ∘ permOf p := by
  induction p generalizing s with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [Exec, permOf, Equiv.coe_trans]
    exact ih (s ∘ Equiv.swap a b)

def touched {I : Type*} [DecidableEq I] : List (I × I) → Finset I
  | [] => ∅
  | (a, b) :: xs => insert a (insert b (touched xs))

lemma card_touched_le {I : Type*} [DecidableEq I] (p : List (I × I)) :
    (touched p).card ≤ 2 * p.length := by
  induction p with
  | nil => simp [touched]
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [touched, List.length_cons]
    have h1 : (insert a (insert b (touched xs))).card ≤ (insert b (touched xs)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (insert b (touched xs)).card ≤ (touched xs).card + 1 :=
      Finset.card_insert_le _ _
    omega

lemma permOf_eq_self_of_notMem_touched {I : Type*} [DecidableEq I]
    {p : List (I × I)} {x : I} (hx : x ∉ touched p) :
    permOf p x = x := by
  induction p with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [touched, Finset.mem_insert, not_or] at hx
    rcases hx with ⟨hxa, hxb, hxs⟩
    simp only [permOf, Equiv.trans_apply, ih hxs]
    exact Equiv.swap_apply_of_ne_of_ne hxa hxb

lemma search_eq_true_iff {n m : ℕ} (w : Fin n → Fin m) (k : ℕ) :
    search w k = true ↔ ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p) := by
  induction k generalizing w with
  | zero =>
    simp only [search, decide_eq_true_eq, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro hw
      exact ⟨[], rfl, hw⟩
    · rintro ⟨p, rfl, hp⟩
      exact hp
  | succ k ih =>
    simp only [search, decide_eq_true_eq]
    constructor
    · rintro (hw | ⟨a, b, hab⟩)
      · exact ⟨[], Nat.zero_le _, hw⟩
      · obtain ⟨p, hlen, hp⟩ := (ih (w ∘ Equiv.swap a b)).mp hab
        exact ⟨(a, b) :: p, Nat.succ_le_succ hlen, hp⟩
    · rintro ⟨p, hlen, hp⟩
      cases p with
      | nil => exact Or.inl hp
      | cons ab xs =>
        rcases ab with ⟨a, b⟩
        right
        refine ⟨a, b, (ih (w ∘ Equiv.swap a b)).mpr ⟨xs, Nat.le_of_succ_le_succ hlen, hp⟩⟩

lemma exists_monotone_aux {n m : ℕ} :
    ∀ (d r : ℕ) (w : Fin n → Fin m), r + d = n →
      (∀ i j : Fin n, i.val < r → i ≤ j → w i ≤ w j) →
      ∃ p : List (Fin n × Fin n), p.length ≤ d ∧ Monotone (Exec w p) := by
  intro d
  induction d with
  | zero =>
    intro r w hrd hmono
    refine ⟨[], le_rfl, fun i j hij => ?_⟩
    exact hmono i j (by omega) hij
  | succ d ih =>
    intro r w hrd hmono
    let r₀ : Fin n := ⟨r, by omega⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => r ≤ i.val)
    have hr₀ : r₀ ∈ S := by simp [S, r₀]
    obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image w ⟨r₀, hr₀⟩
    have hi₀r : r ≤ i₀.val := (Finset.mem_filter.mp hi₀S).2
    let w' : Fin n → Fin m := w ∘ Equiv.swap r₀ i₀
    have hw'_mono : ∀ i j : Fin n, i.val < r + 1 → i ≤ j → w' i ≤ w' j := by
      intro i j hi hij
      have hswap_fix : ∀ x : Fin n, x.val < r → Equiv.swap r₀ i₀ x = x := fun x hx =>
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [r₀]; omega))
          (Fin.ne_of_val_ne (by omega))
      have hswap_ge : ∀ x : Fin n, r ≤ x.val → r ≤ (Equiv.swap r₀ i₀ x).val := by
        intro x hx
        by_cases hxr : x = r₀
        · subst hxr; simp [hi₀r]
        · by_cases hxi : x = i₀
          · subst hxi; simp [r₀]
          · rw [Equiv.swap_apply_of_ne_of_ne hxr hxi]; exact hx
      by_cases hir : i.val < r
      · dsimp only [w', Function.comp_apply]
        rw [hswap_fix i hir]
        by_cases hjr : j.val < r
        · rw [hswap_fix j hjr]
          exact hmono i j hir hij
        · have hjge : r ≤ j.val := by omega
          have hj' : r ≤ (Equiv.swap r₀ i₀ j).val := hswap_ge j hjge
          exact hmono i (Equiv.swap r₀ i₀ j) hir (Fin.le_def.mpr (by omega))
      · have hir' : i = r₀ := Fin.ext (by simp [r₀]; omega)
        subst hir'
        have hw'r : w' r₀ = w i₀ := by simp [w']
        rw [hw'r]
        dsimp only [w', Function.comp_apply]
        have hjge : r ≤ j.val := by omega
        have hjmem : Equiv.swap r₀ i₀ j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_ge j hjge⟩
        exact hi₀min _ hjmem
    obtain ⟨p, hlen, hp⟩ := ih (r + 1) w' (by omega) hw'_mono
    exact ⟨(r₀, i₀) :: p, Nat.succ_le_succ hlen, hp⟩

lemma monotone_imp_grouped {n m : ℕ} {w : Fin n → Fin m} (hw : Monotone w) : Grouped w := by
  intro i j l hij hjl hil
  have h1 : w i ≤ w j := hw hij
  have h2 : w j ≤ w l := hw hjl
  rw [← hil] at h2
  exact le_antisymm h2 h1

lemma exists_grouped_within_n {n m : ℕ} (w : Fin n → Fin m) :
    ∃ p : List (Fin n × Fin n), p.length ≤ n ∧ Grouped (Exec w p) := by
  obtain ⟨p, hlen, hm⟩ := exists_monotone_aux n 0 w (Nat.zero_add n) (fun i _ hi _ => by omega)
  exact ⟨p, hlen, monotone_imp_grouped hm⟩

theorem minimum_isLeast {n m : ℕ} (w : Fin n → Fin m) :
    IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)} (minimum w) := by
  let S := {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)}
  let good := (Finset.range n).filter fun k => search w k = true
  constructor
  · have hmem := Finset.min'_mem (insert n good) (Finset.insert_nonempty n good)
    change minimum w ∈ insert n good at hmem
    rcases Finset.mem_insert.mp hmem with hmin | hmin
    · rw [hmin]
      exact exists_grouped_within_n w
    · exact (search_eq_true_iff w (minimum w)).mp (Finset.mem_filter.mp hmin).2
  · intro k hk
    by_cases hkn : k < n
    · have hk_good : k ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,
        (search_eq_true_iff w k).mpr hk⟩
      exact Finset.min'_le (insert n good) k (Finset.mem_insert_of_mem hk_good)
    · have hle : minimum w ≤ n := Finset.min'_le (insert n good) n (Finset.mem_insert_self n good)
      omega

end Section1

section Section2

def iterPerm {I : Type*} (σ : Equiv.Perm I) : ℕ → I → I
  | 0, x => x
  | k + 1, x => σ (iterPerm σ k x)

lemma iterPerm_zero {I : Type*} (σ : Equiv.Perm I) (x : I) : iterPerm σ 0 x = x := rfl

lemma iterPerm_succ {I : Type*} (σ : Equiv.Perm I) (k : ℕ) (x : I) :
    iterPerm σ (k + 1) x = σ (iterPerm σ k x) := rfl

lemma iterPerm_add {I : Type*} (σ : Equiv.Perm I) (a b : ℕ) (x : I) :
    iterPerm σ (a + b) x = iterPerm σ a (iterPerm σ b x) := by
  induction a with
  | zero => simp [iterPerm]
  | succ a ih => simp [Nat.succ_add, iterPerm, ih]

lemma iterPerm_injective {I : Type*} (σ : Equiv.Perm I) (k : ℕ) :
    Function.Injective (iterPerm σ k) := by
  induction k with
  | zero => intro x y h; exact h
  | succ k ih => intro x y h; exact ih (σ.injective h)

lemma iterPerm_mod {I : Type*} (σ : Equiv.Perm I) {d : ℕ} (_hd : 0 < d) {x : I}
    (hdx : iterPerm σ d x = x) (k : ℕ) :
    iterPerm σ k x = iterPerm σ (k % d) x := by
  have hdiv : ∀ q r : ℕ, iterPerm σ (q * d + r) x = iterPerm σ r x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm d r, ← Nat.add_assoc,
        iterPerm_add, hdx, ih]
  conv_lhs => rw [← Nat.div_add_mod k d, Nat.mul_comm]
  exact hdiv (k / d) (k % d)

variable {I : Type*} [Fintype I] [DecidableEq I]

def orbit (σ : Equiv.Perm I) (x : I) : Finset I :=
  (Finset.range (Fintype.card I + 1)).image (fun k => iterPerm σ k x)

omit [DecidableEq I] in
lemma exists_pos_iterPerm_eq (σ : Equiv.Perm I) (x : I) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card I ∧ iterPerm σ d x = x := by
  let f : Fin (Fintype.card I + 1) → I := fun i => iterPerm σ i.val x
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hcard
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact Or.inl h
    · exact absurd (Fin.ext h) hne
    · exact Or.inr h
  suffices h : ∀ a b : ℕ, a < b → b ≤ Fintype.card I → iterPerm σ a x = iterPerm σ b x →
      ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card I ∧ iterPerm σ d x = x by
    rcases hlt_or with hlt | hlt
    · exact h i.val j.val hlt (by omega) hij
    · exact h j.val i.val hlt (by omega) hij.symm
  intro a b hab hb heq
  refine ⟨b - a, by omega, by omega, ?_⟩
  induction a generalizing b with
  | zero => simpa [iterPerm] using heq.symm
  | succ a ih =>
    have hpred : iterPerm σ a x = iterPerm σ (b - 1) x := by
      apply σ.injective
      rw [← iterPerm_succ, ← iterPerm_succ, Nat.sub_add_cancel (by omega)]
      exact heq
    have hsub : b - 1 - a = b - (a + 1) := by omega
    rw [← hsub]
    exact ih (b - 1) (by omega) (by omega) hpred

lemma mem_orbit_iff (σ : Equiv.Perm I) (x y : I) :
    y ∈ orbit σ x ↔ ∃ k : ℕ, iterPerm σ k x = y := by
  constructor
  · intro hy
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨d, hdpos, hdle, hdx⟩ := exists_pos_iterPerm_eq σ x
    rw [iterPerm_mod σ hdpos hdx k]
    exact Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr ((Nat.mod_lt k hdpos).trans_le (by omega)), rfl⟩

lemma mem_orbit_self (σ : Equiv.Perm I) (x : I) : x ∈ orbit σ x :=
  (mem_orbit_iff σ x x).mpr ⟨0, rfl⟩

lemma mem_orbit_symm {σ : Equiv.Perm I} {x y : I} (h : y ∈ orbit σ x) : x ∈ orbit σ y := by
  obtain ⟨k, rfl⟩ := (mem_orbit_iff σ x y).mp h
  obtain ⟨d, hdpos, _, hdx⟩ := exists_pos_iterPerm_eq σ x
  have hmul : ∃ m : ℕ, k ≤ m * d := ⟨k, by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * d := Nat.mul_le_mul_left k hdpos⟩
  obtain ⟨m, hm⟩ := hmul
  have hpow : iterPerm σ (m * d) x = x := by
    clear hm
    induction m with
    | zero => simp [iterPerm]
    | succ m ih =>
      rw [Nat.succ_mul, iterPerm_add, hdx, ih]
  refine (mem_orbit_iff σ (iterPerm σ k x) x).mpr ⟨m * d - k, ?_⟩
  rw [← iterPerm_add, Nat.sub_add_cancel hm, hpow]

lemma mem_orbit_trans {σ : Equiv.Perm I} {x y z : I}
    (hxy : y ∈ orbit σ x) (hyz : z ∈ orbit σ y) : z ∈ orbit σ x := by
  obtain ⟨a, rfl⟩ := (mem_orbit_iff σ x y).mp hxy
  obtain ⟨b, rfl⟩ := (mem_orbit_iff σ (iterPerm σ a x) z).mp hyz
  exact (mem_orbit_iff σ x _).mpr ⟨b + a, iterPerm_add σ b a x⟩

lemma orbit_eq_of_mem {σ : Equiv.Perm I} {x y : I} (h : y ∈ orbit σ x) :
    orbit σ y = orbit σ x := by
  ext z
  exact ⟨fun hz => mem_orbit_trans h hz, fun hz => mem_orbit_trans (mem_orbit_symm h) hz⟩

def cycles (σ : Equiv.Perm I) : Finset (Finset I) :=
  Finset.univ.image (orbit σ)

def numCycles (σ : Equiv.Perm I) : ℕ :=
  (cycles σ).card

lemma orbit_refl (x : I) : orbit (Equiv.refl I) x = {x} := by
  ext y
  rw [mem_orbit_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih => simpa [iterPerm] using ih
  · rintro rfl
    exact ⟨0, rfl⟩

lemma numCycles_refl : numCycles (Equiv.refl I) = Fintype.card I := by
  unfold numCycles cycles
  have hinj : Function.Injective (orbit (Equiv.refl I)) := by
    intro x y h
    have h1 : x ∈ ({y} : Finset I) := by
      rw [← orbit_refl y, ← h]
      exact mem_orbit_self _ x
    exact Finset.mem_singleton.mp h1
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]

lemma numCycles_swap_mul_of_mem (σ : Equiv.Perm I) {a b : I} (hab : a ≠ b)
    (hmem : b ∈ orbit σ a) :
    numCycles (σ.trans (Equiv.swap a b)) = numCycles σ + 1 := by
  let τ := σ.trans (Equiv.swap a b)
  have hb_ex : ∃ k : ℕ, 0 < k ∧ iterPerm σ k a = b := by
    obtain ⟨k, hk⟩ := (mem_orbit_iff σ a b).mp hmem
    cases k with
    | zero => exact absurd hk hab
    | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩
  have ha_ex : ∃ k : ℕ, 0 < k ∧ iterPerm σ k a = a := by
    obtain ⟨d, hdpos, _, hdx⟩ := exists_pos_iterPerm_eq σ a
    exact ⟨d, hdpos, hdx⟩
  let m := Nat.find hb_ex
  have hm_pos : 0 < m := (Nat.find_spec hb_ex).1
  have hm_eq : iterPerm σ m a = b := (Nat.find_spec hb_ex).2
  have hm_min : ∀ j : ℕ, 0 < j → j < m → iterPerm σ j a ≠ b := fun j hj0 hjm hjeq =>
    Nat.find_min hb_ex hjm ⟨hj0, hjeq⟩
  let p := Nat.find ha_ex
  have hp_pos : 0 < p := (Nat.find_spec ha_ex).1
  have hp_eq : iterPerm σ p a = a := (Nat.find_spec ha_ex).2
  have hp_min : ∀ j : ℕ, 0 < j → j < p → iterPerm σ j a ≠ a := fun j hj0 hjp hjeq =>
    Nat.find_min ha_ex hjp ⟨hj0, hjeq⟩
  have hm_lt_p : m < p := by
    by_contra hge
    have hle : p ≤ m := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with hpm | hlt
    · rw [← hpm] at hm_eq
      exact hab (hp_eq.symm.trans hm_eq)
    · have hback : iterPerm σ (m - p) a = b := by
        have := iterPerm_add σ (m - p) p a
        rw [Nat.sub_add_cancel hle, hp_eq] at this
        rw [← this, hm_eq]
      have hpos' : 0 < m - p := Nat.sub_pos_of_lt hlt
      exact hm_min (m - p) hpos' (by omega) hback
  have hτ_a_lt : ∀ j : ℕ, j < m → iterPerm τ j a = iterPerm σ j a := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterPerm_succ, ih (by omega), iterPerm_succ]
      simp only [τ, Equiv.trans_apply]
      have hne_a : iterPerm σ (j + 1) a ≠ a := hp_min (j + 1) (Nat.succ_pos j) (by omega)
      have hne_b : iterPerm σ (j + 1) a ≠ b := hm_min (j + 1) (Nat.succ_pos j) hj
      rw [iterPerm_succ] at hne_a hne_b
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hτ_a_m : iterPerm τ m a = a := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    rw [hm1, iterPerm_succ, hτ_a_lt (m - 1) (by omega)]
    simp only [τ, Equiv.trans_apply]
    rw [← iterPerm_succ, ← hm1, hm_eq, Equiv.swap_apply_right]
  have hτ_b_lt : ∀ j : ℕ, j < p - m → iterPerm τ j b = iterPerm σ (m + j) a := by
    intro j hj
    induction j with
    | zero => simp [iterPerm, hm_eq]
    | succ j ih =>
      rw [iterPerm_succ, ih (by omega)]
      simp only [τ, Equiv.trans_apply]
      rw [← iterPerm_succ]
      have hne_a : iterPerm σ (m + j + 1) a ≠ a :=
        hp_min (m + j + 1) (by omega) (by omega)
      have hne_b : iterPerm σ (m + j + 1) a ≠ b := by
        intro hbeq
        have hbeq2 : iterPerm σ (m + (j + 1)) a = iterPerm σ m a := by
          rw [← Nat.add_assoc]
          exact hbeq.trans hm_eq.symm
        rw [iterPerm_add] at hbeq2
        exact hp_min (j + 1) (Nat.succ_pos j) (by omega) (iterPerm_injective σ m hbeq2)
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Nat.add_assoc]
  have hτ_b_pm : iterPerm τ (p - m) b = b := by
    have hpm : p - m = (p - m - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hm_lt_p)).symm
    rw [hpm, iterPerm_succ, hτ_b_lt (p - m - 1) (by omega)]
    simp only [τ, Equiv.trans_apply]
    rw [← iterPerm_succ]
    have hsum : m + (p - m - 1) + 1 = p := by omega
    rw [hsum, hp_eq, Equiv.swap_apply_left]
  -- Now relate orbits of τ to orbits of σ
  have horb_a_sub : orbit τ a ⊆ orbit σ a := by
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_orbit_iff τ a y).mp hy
    rw [iterPerm_mod τ hm_pos hτ_a_m k, hτ_a_lt (k % m) (Nat.mod_lt k hm_pos)]
    exact (mem_orbit_iff σ a _).mpr ⟨k % m, rfl⟩
  have hb_not_orb_a : b ∉ orbit τ a := by
    intro hy
    obtain ⟨k, hk⟩ := (mem_orbit_iff τ a b).mp hy
    rw [iterPerm_mod τ hm_pos hτ_a_m k, hτ_a_lt (k % m) (Nat.mod_lt k hm_pos)] at hk
    cases hrem : k % m with
    | zero =>
      rw [hrem, iterPerm_zero] at hk
      exact hab hk
    | succ j =>
      rw [hrem] at hk
      exact hm_min (j + 1) (Nat.succ_pos j) (by rw [← hrem]; exact Nat.mod_lt k hm_pos) hk
  have horb_union : ∀ y ∈ orbit σ a, y ∈ orbit τ a ∨ y ∈ orbit τ b := by
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_orbit_iff σ a y).mp hy
    rw [iterPerm_mod σ hp_pos hp_eq k]
    by_cases hlt : k % p < m
    · left
      rw [← hτ_a_lt (k % p) hlt]
      exact (mem_orbit_iff τ a _).mpr ⟨k % p, rfl⟩
    · right
      have hge : m ≤ k % p := Nat.le_of_not_lt hlt
      have hdiff : k % p - m < p - m := by
        have := Nat.mod_lt k hp_pos
        omega
      have heq : iterPerm σ (k % p) a = iterPerm τ (k % p - m) b := by
        rw [hτ_b_lt (k % p - m) hdiff, Nat.add_sub_cancel' hge]
      rw [heq]
      exact (mem_orbit_iff τ b _).mpr ⟨k % p - m, rfl⟩
  have horb_b_sub : orbit τ b ⊆ orbit σ a := by
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_orbit_iff τ b y).mp hy
    rw [iterPerm_mod τ (Nat.sub_pos_of_lt hm_lt_p) hτ_b_pm k,
      hτ_b_lt (k % (p - m)) (Nat.mod_lt k (Nat.sub_pos_of_lt hm_lt_p))]
    exact (mem_orbit_iff σ a _).mpr ⟨m + k % (p - m), rfl⟩
  have horb_other : ∀ x : I, x ∉ orbit σ a → orbit τ x = orbit σ x := by
    intro x hx
    have hiter : ∀ k : ℕ, iterPerm τ k x = iterPerm σ k x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterPerm_succ, ih, iterPerm_succ]
        simp only [τ, Equiv.trans_apply]
        have hmem_x : iterPerm σ (k + 1) x ∈ orbit σ x := (mem_orbit_iff σ x _).mpr ⟨k + 1, rfl⟩
        have hne_a : iterPerm σ (k + 1) x ≠ a := by
          rintro rfl
          exact hx (mem_orbit_symm hmem_x)
        have hne_b : iterPerm σ (k + 1) x ≠ b := by
          rintro rfl
          exact hx (mem_orbit_trans hmem (mem_orbit_symm hmem_x))
        rw [iterPerm_succ] at hne_a hne_b
        exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
    ext y
    rw [mem_orbit_iff, mem_orbit_iff]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by simpa [hiter k] using hk⟩
  have hcycles_eq : cycles τ = insert (orbit τ a) (insert (orbit τ b) ((cycles σ).erase (orbit σ a))) := by
    ext C
    simp only [cycles, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ orbit σ a
      · rcases horb_union x hx with hxa | hxb
        · exact Or.inl (orbit_eq_of_mem hxa)
        · exact Or.inr (Or.inl (orbit_eq_of_mem hxb))
      · right; right
        refine ⟨?_, x, (horb_other x hx).symm⟩
        intro heq
        exact hx (by rw [← heq]; exact mem_orbit_self τ x)
    · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · have hx : x ∉ orbit σ a := fun h => hne (orbit_eq_of_mem h)
        exact ⟨x, horb_other x hx⟩
  have hne_ab : orbit τ a ≠ orbit τ b := by
    intro heq
    exact hb_not_orb_a (by rw [heq]; exact mem_orbit_self τ b)
  have ha_not_erased : orbit τ a ∉ (cycles σ).erase (orbit σ a) := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hxmem⟩
    obtain ⟨x, _, hxeq⟩ := Finset.mem_image.mp hxmem
    have hsub : orbit σ x ⊆ orbit σ a := hxeq.symm ▸ horb_a_sub
    have hx : x ∈ orbit σ a := hsub (mem_orbit_self σ x)
    exact hne (hxeq.symm.trans (orbit_eq_of_mem hx))
  have hb_not_erased : orbit τ b ∉ (cycles σ).erase (orbit σ a) := by
    intro hmem
    rcases Finset.mem_erase.mp hmem with ⟨hne, hxmem⟩
    obtain ⟨x, _, hxeq⟩ := Finset.mem_image.mp hxmem
    have hsub : orbit σ x ⊆ orbit σ a := hxeq.symm ▸ horb_b_sub
    have hx : x ∈ orbit σ a := hsub (mem_orbit_self σ x)
    exact hne (hxeq.symm.trans (orbit_eq_of_mem hx))
  unfold numCycles
  rw [hcycles_eq, Finset.card_insert_of_notMem (by simp [hne_ab, ha_not_erased]),
    Finset.card_insert_of_notMem hb_not_erased]
  have ha_mem_cycles : orbit σ a ∈ cycles σ := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hcard_erase := Finset.card_erase_add_one ha_mem_cycles
  omega

lemma mem_orbit_swap_mul_of_notMem (σ : Equiv.Perm I) {a b : I} (hnot : b ∉ orbit σ a) :
    b ∈ orbit (σ.trans (Equiv.swap a b)) a := by
  let τ := σ.trans (Equiv.swap a b)
  have ha_ex : ∃ k : ℕ, 0 < k ∧ iterPerm σ k a = a := by
    obtain ⟨d, hdpos, _, hdx⟩ := exists_pos_iterPerm_eq σ a
    exact ⟨d, hdpos, hdx⟩
  let p := Nat.find ha_ex
  have hp_pos : 0 < p := (Nat.find_spec ha_ex).1
  have hp_eq : iterPerm σ p a = a := (Nat.find_spec ha_ex).2
  have hp_min : ∀ j : ℕ, 0 < j → j < p → iterPerm σ j a ≠ a := fun j hj0 hjp hjeq =>
    Nat.find_min ha_ex hjp ⟨hj0, hjeq⟩
  have hτ_lt : ∀ j : ℕ, j < p → iterPerm τ j a = iterPerm σ j a := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterPerm_succ, ih (by omega), iterPerm_succ]
      simp only [τ, Equiv.trans_apply]
      have hne_a : iterPerm σ (j + 1) a ≠ a := hp_min (j + 1) (Nat.succ_pos j) hj
      have hne_b : iterPerm σ (j + 1) a ≠ b := by
        rintro hbeq
        exact hnot ((mem_orbit_iff σ a b).mpr ⟨j + 1, hbeq⟩)
      rw [iterPerm_succ] at hne_a hne_b
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hτ_p : iterPerm τ p a = b := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
    rw [hp1, iterPerm_succ, hτ_lt (p - 1) (by omega)]
    simp only [τ, Equiv.trans_apply]
    rw [← iterPerm_succ, ← hp1, hp_eq, Equiv.swap_apply_left]
  exact (mem_orbit_iff τ a b).mpr ⟨p, hτ_p⟩

lemma numCycles_le_swap_mul_add_one (σ : Equiv.Perm I) (a b : I) :
    numCycles σ ≤ numCycles (σ.trans (Equiv.swap a b)) + 1 := by
  by_cases hab : a = b
  · subst hab
    simp
  · by_cases hmem : b ∈ orbit σ a
    · rw [numCycles_swap_mul_of_mem σ hab hmem]
      omega
    · have hmem' : b ∈ orbit (σ.trans (Equiv.swap a b)) a :=
        mem_orbit_swap_mul_of_notMem σ hmem
      have hback : (σ.trans (Equiv.swap a b)).trans (Equiv.swap a b) = σ := by
        ext x
        simp
      have hsplit := numCycles_swap_mul_of_mem (σ.trans (Equiv.swap a b)) hab hmem'
      rw [hback] at hsplit
      omega

lemma card_le_numCycles_add_length (p : List (I × I)) :
    Fintype.card I ≤ numCycles (permOf p) + p.length := by
  induction p with
  | nil =>
    simp [permOf, numCycles_refl]
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [permOf, List.length_cons]
    have h := numCycles_le_swap_mul_add_one (permOf xs) a b
    omega

lemma numCycles_le_card (σ : Equiv.Perm I) : numCycles σ ≤ Fintype.card I := by
  unfold numCycles cycles
  exact Finset.card_image_le.trans (by simp)

lemma exists_list_permOf_eq_aux :
    ∀ k : ℕ, ∀ τ : Equiv.Perm I, Fintype.card I - numCycles τ = k →
      ∃ q : List (I × I), q.length = k ∧ permOf q = τ ∧
        ∀ ab ∈ q, τ ab.1 ≠ ab.1 ∧ τ ab.2 ≠ ab.2 := by
  intro k
  induction k with
  | zero =>
    intro τ hk
    have hle := numCycles_le_card τ
    have hcard : numCycles τ = Fintype.card I := by omega
    have hc : (Finset.univ.image (orbit τ)).card = (Finset.univ : Finset I).card := by
      rw [Finset.card_univ]; exact hcard
    have hfix : ∀ x : I, τ x = x := by
      intro x
      have horb : τ x ∈ orbit τ x := (mem_orbit_iff τ x (τ x)).mpr ⟨1, rfl⟩
      have heq : orbit τ (τ x) = orbit τ x := orbit_eq_of_mem horb
      exact (Finset.card_image_iff.mp hc) (Finset.mem_univ (τ x)) (Finset.mem_univ x) heq
    have h1 : τ = Equiv.refl I := by ext x; exact hfix x
    refine ⟨[], rfl, h1.symm, by simp⟩
  | succ k ih =>
    intro τ hk
    have hnot_id : ¬ ∀ x : I, τ x = x := by
      intro hfix
      have h1 : τ = Equiv.refl I := by ext x; exact hfix x
      rw [h1, numCycles_refl, Nat.sub_self] at hk
      exact Nat.noConfusion hk
    simp only [not_forall] at hnot_id
    obtain ⟨a, ha⟩ := hnot_id
    let b := τ a
    have hab : a ≠ b := fun h => ha h.symm
    have hmem : b ∈ orbit τ a := (mem_orbit_iff τ a b).mpr ⟨1, rfl⟩
    let τ' := τ.trans (Equiv.swap a b)
    have hcyc : numCycles τ' = numCycles τ + 1 := numCycles_swap_mul_of_mem τ hab hmem
    have hk' : Fintype.card I - numCycles τ' = k := by
      have hle := numCycles_le_card τ'
      omega
    obtain ⟨q', hq'len, hq'perm, hq'moved⟩ := ih τ' hk'
    refine ⟨(a, b) :: q', by simp [hq'len], ?_, ?_⟩
    · simp only [permOf, hq'perm, τ']
      ext x
      simp
    · rintro ⟨u, v⟩ huv
      rcases List.mem_cons.mp huv with h0 | htail
      · injection h0 with hu hv
        subst hu; subst hv
        refine ⟨ha, fun htb => ?_⟩
        exact hab (τ.injective htb.symm)
      · obtain ⟨hu, hv⟩ := hq'moved (u, v) htail
        have hnotfix : ∀ x : I, τ' x ≠ x → τ x ≠ x := by
          intro x hx htx
          apply hx
          simp only [τ', Equiv.trans_apply, htx]
          have hxa : x ≠ a := fun h => ha (h ▸ htx)
          have hxb : x ≠ b := by
            rintro rfl
            have hta : τ a = a := τ.injective htx
            exact ha hta
          exact Equiv.swap_apply_of_ne_of_ne hxa hxb
        exact ⟨hnotfix u hu, hnotfix v hv⟩

lemma exists_list_permOf_eq (τ : Equiv.Perm I) :
    ∃ q : List (I × I), q.length = Fintype.card I - numCycles τ ∧ permOf q = τ ∧
      ∀ ab ∈ q, τ ab.1 ≠ ab.1 ∧ τ ab.2 ≠ ab.2 :=
  exists_list_permOf_eq_aux (Fintype.card I - numCycles τ) τ rfl

end Section2

section Section3

lemma card_cell (n m : ℕ) : Fintype.card (Cell n m) = m * (3 * n + 1) := by
  simp only [Cell, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  rw [show n + (2 * n + 1) = 3 * n + 1 by omega]

def activeCell {n m : ℕ} (t : Fin n → Fin m) (i : Fin n) : Cell n m := (t i, Sum.inl i)

lemma activeCell_injective {n m : ℕ} (t : Fin n → Fin m) :
    Function.Injective (activeCell t) := by
  intro i j hij
  injection hij with _ hsum
  exact Sum.inl.inj hsum

lemma padded_activeCell {n m : ℕ} (s t : Fin n → Fin m) (i : Fin n) :
    padded s t (activeCell t i) = s i := by
  simp [activeCell, padded]

lemma padded_nonActive {n m : ℕ} (s t : Fin n → Fin m) {x : Cell n m}
    (hx : ∀ i : Fin n, x ≠ activeCell t i) : padded s t x = x.1 := by
  rcases x with ⟨c, (i | j)⟩
  · simp only [padded]
    split_ifs with hti
    · exfalso
      apply hx i
      simp [activeCell, hti]
    · rfl
  · rfl

lemma padded_comp_swap_active {n m : ℕ} (s t : Fin n → Fin m) (a b : Fin n) :
    padded s t ∘ Equiv.swap (activeCell t a) (activeCell t b) = padded (s ∘ Equiv.swap a b) t := by
  funext x
  rw [Function.comp_apply]
  by_cases hxa : x = activeCell t a
  · subst hxa
    rw [Equiv.swap_apply_left, padded_activeCell, padded_activeCell, Function.comp_apply,
      Equiv.swap_apply_left]
  · by_cases hxb : x = activeCell t b
    · subst hxb
      rw [Equiv.swap_apply_right, padded_activeCell, padded_activeCell, Function.comp_apply,
        Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rcases x with ⟨c, (i | j)⟩
      · simp only [padded]
        split_ifs with hti
        · have hia : i ≠ a := fun h => hxa (by subst h; simp [activeCell, hti])
          have hib : i ≠ b := fun h => hxb (by subst h; simp [activeCell, hti])
          simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
        · rfl
      · rfl

lemma Exec_padded_map {n m : ℕ} (s t : Fin n → Fin m) (q : List (Fin n × Fin n)) :
    Exec (padded s t) (q.map (fun ab => (activeCell t ab.1, activeCell t ab.2))) =
      padded (Exec s q) t := by
  induction q generalizing s with
  | nil => rfl
  | cons ab xs ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.map_cons, Exec, padded_comp_swap_active]
    exact ih (s ∘ Equiv.swap a b)

lemma padded_self {n m : ℕ} (t : Fin n → Fin m) : padded t t = Prod.fst := by
  funext x
  rcases x with ⟨c, (i | j)⟩
  · simp only [padded]
    split_ifs with hti
    · exact hti
    · rfl
  · rfl

lemma rowGrouped_fst (n m : ℕ) : RowGrouped (cellRank n) (Prod.fst : Cell n m → Fin m) := by
  intro x y z hxy hyz hxz
  have h1 : x.1 ≤ y.1 := by
    rcases hxy with hlt | ⟨heq, _⟩
    · exact Nat.le_of_lt hlt
    · exact le_of_eq heq
  have h2 : y.1 ≤ z.1 := by
    rcases hyz with hlt | ⟨heq, _⟩
    · exact Nat.le_of_lt hlt
    · exact le_of_eq heq
  rw [← hxz] at h2
  exact Fin.ext (Nat.le_antisymm h2 h1)

lemma within_imp_rowGrouped {n m k : ℕ} {s t : Fin n → Fin m} (hw : Within s t k) :
    ∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧ RowGrouped (cellRank n) (Exec (padded s t) p) := by
  obtain ⟨q, hlen, hq⟩ := hw
  refine ⟨q.map (fun ab => (activeCell t ab.1, activeCell t ab.2)), by simp [hlen], ?_⟩
  rw [Exec_padded_map, hq, padded_self]
  exact rowGrouped_fst n m

def permOfActiveFun {n m : ℕ} (t : Fin n → Fin m) (π : Equiv.Perm (Fin n)) :
    Cell n m → Cell n m
  | (c, Sum.inl i) => if t i = c then (t (π i), Sum.inl (π i)) else (c, Sum.inl i)
  | (c, Sum.inr j) => (c, Sum.inr j)

lemma permOfActiveFun_comp {n m : ℕ} (t : Fin n → Fin m) (π₁ π₂ : Equiv.Perm (Fin n))
    (x : Cell n m) :
    permOfActiveFun t π₁ (permOfActiveFun t π₂ x) = permOfActiveFun t (π₂.trans π₁) x := by
  rcases x with ⟨c, (i | j)⟩
  · simp only [permOfActiveFun]
    by_cases h1 : t i = c
    · rw [if_pos h1]
      simp [h1]
    · rw [if_neg h1]
      simp [h1]
  · rfl

lemma permOfActiveFun_refl {n m : ℕ} (t : Fin n → Fin m) (x : Cell n m) :
    permOfActiveFun t (Equiv.refl (Fin n)) x = x := by
  rcases x with ⟨c, (i | j)⟩
  · simp only [permOfActiveFun, Equiv.refl_apply]
    split_ifs with h
    · simp [h]
    · rfl
  · rfl

def permOfActive {n m : ℕ} (t : Fin n → Fin m) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Cell n m) where
  toFun := permOfActiveFun t π
  invFun := permOfActiveFun t π.symm
  left_inv x := by
    rw [permOfActiveFun_comp]
    have h : π.trans π.symm = Equiv.refl (Fin n) := by ext y; simp
    rw [h, permOfActiveFun_refl]
  right_inv x := by
    rw [permOfActiveFun_comp]
    have h : π.symm.trans π = Equiv.refl (Fin n) := by ext y; simp
    rw [h, permOfActiveFun_refl]

lemma padded_eq_fst_permOfActive {n m : ℕ} (s t : Fin n → Fin m) (π : Equiv.Perm (Fin n))
    (hst : s = t ∘ π) (x : Cell n m) :
    padded s t x = (permOfActive t π x).1 := by
  rcases x with ⟨c, (i | j)⟩
  · simp only [padded, permOfActive, Equiv.coe_fn_mk, permOfActiveFun]
    split_ifs with h
    · rw [hst, Function.comp_apply]
    · rfl
  · rfl

lemma card_row_eq {n m : ℕ} (c : Fin m) :
    (Finset.univ.filter (fun y : Cell n m => y.1 = c)).card = 3 * n + 1 := by
  have hbij : (Finset.univ.filter (fun y : Cell n m => y.1 = c)).card =
      (Finset.univ : Finset (Fin n ⊕ Fin (2 * n + 1))).card := by
    refine Finset.card_bij (fun y _ => y.2) (fun y _ => Finset.mem_univ _) ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      rcases y₁ with ⟨a₁, b₁⟩
      rcases y₂ with ⟨a₂, b₂⟩
      dsimp at h1 h2 heq
      subst h1; subst h2; subst heq; rfl
    · intro k _
      exact ⟨(c, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hbij]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  omega

lemma cellRank_lt {n : ℕ} (b : Fin n ⊕ Fin (2 * n + 1)) : cellRank n b < 3 * n + 1 := by
  rcases b with i | j
  · simp [cellRank]; omega
  · simp [cellRank]; omega

def cellIdx (n m : ℕ) (x : Cell n m) : ℕ :=
  x.1.val * (3 * n + 1) + cellRank n x.2

lemma cellIdx_lt {n m : ℕ} (x : Cell n m) : cellIdx n m x < m * (3 * n + 1) := by
  unfold cellIdx
  have h1 : cellRank n x.2 < 3 * n + 1 := cellRank_lt x.2
  have h2 : x.1.val + 1 ≤ m := x.1.isLt
  calc x.1.val * (3 * n + 1) + cellRank n x.2
      < x.1.val * (3 * n + 1) + (3 * n + 1) := Nat.add_lt_add_left h1 _
    _ = (x.1.val + 1) * (3 * n + 1) := by rw [Nat.add_mul x.1.val 1 (3 * n + 1), Nat.one_mul]
    _ ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ h2

lemma cellRank_injective (n : ℕ) : Function.Injective (cellRank n) := by
  intro a b h
  rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
  · simp only [cellRank, Sum.elim_inl] at h
    exact congrArg Sum.inl (Fin.ext h)
  · simp only [cellRank, Sum.elim_inl, Sum.elim_inr] at h; omega
  · simp only [cellRank, Sum.elim_inr, Sum.elim_inl] at h; omega
  · simp only [cellRank, Sum.elim_inr] at h
    exact congrArg Sum.inr (Fin.ext (by omega))

lemma cellIdx_injective (n m : ℕ) : Function.Injective (cellIdx n m) := by
  intro x y hxy
  unfold cellIdx at hxy
  have hx := cellRank_lt x.2
  have hy := cellRank_lt y.2
  have hrow : x.1.val = y.1.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : x.1.val * (3 * n + 1) + cellRank n x.2 < (x.1.val + 1) * (3 * n + 1) := by
        rw [Nat.add_mul x.1.val 1 (3 * n + 1), Nat.one_mul]
        exact Nat.add_lt_add_left hx _
      have hge : (x.1.val + 1) * (3 * n + 1) ≤ y.1.val * (3 * n + 1) + cellRank n y.2 :=
        (Nat.mul_le_mul_right _ hlt).trans (Nat.le_add_right _ _)
      omega
    · have hle : y.1.val * (3 * n + 1) + cellRank n y.2 < (y.1.val + 1) * (3 * n + 1) := by
        rw [Nat.add_mul y.1.val 1 (3 * n + 1), Nat.one_mul]
        exact Nat.add_lt_add_left hy _
      have hge : (y.1.val + 1) * (3 * n + 1) ≤ x.1.val * (3 * n + 1) + cellRank n x.2 :=
        (Nat.mul_le_mul_right _ hgt).trans (Nat.le_add_right _ _)
      omega
  have hcol : cellRank n x.2 = cellRank n y.2 := by
    rw [hrow] at hxy
    omega
  have h2 : x.2 = y.2 := cellRank_injective n hcol
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  dsimp at hrow h2
  rw [Fin.ext hrow, h2]

lemma rowLE_iff_cellIdx_le {n m : ℕ} (x y : Cell n m) :
    RowLE (cellRank n) x y ↔ cellIdx n m x ≤ cellIdx n m y := by
  unfold RowLE cellIdx
  have hx := cellRank_lt x.2
  have hy := cellRank_lt y.2
  constructor
  · rintro (hlt | ⟨heq, hrank⟩)
    · have hlt' : x.1.val + 1 ≤ y.1.val := hlt
      calc x.1.val * (3 * n + 1) + cellRank n x.2
          ≤ (x.1.val + 1) * (3 * n + 1) := by
              rw [Nat.add_mul x.1.val 1 (3 * n + 1), Nat.one_mul]
              exact Nat.le_of_lt (Nat.add_lt_add_left hx _)
        _ ≤ y.1.val * (3 * n + 1) := Nat.mul_le_mul_right _ hlt'
        _ ≤ y.1.val * (3 * n + 1) + cellRank n y.2 := Nat.le_add_right _ _
    · rw [heq]
      exact Nat.add_le_add_left hrank _
  · intro hle
    rcases Nat.lt_trichotomy x.1.val y.1.val with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨Fin.ext heq, ?_⟩
      rw [heq] at hle
      omega
    · exfalso
      have hgt' : y.1.val + 1 ≤ x.1.val := hgt
      have h1 : y.1.val * (3 * n + 1) + cellRank n y.2 < (y.1.val + 1) * (3 * n + 1) := by
        rw [Nat.add_mul y.1.val 1 (3 * n + 1), Nat.one_mul]
        exact Nat.add_lt_add_left hy _
      have h2 : (y.1.val + 1) * (3 * n + 1) ≤ x.1.val * (3 * n + 1) + cellRank n x.2 :=
        (Nat.mul_le_mul_right _ hgt').trans (Nat.le_add_right _ _)
      omega

lemma card_filter_mem_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (w : α → β) (k : ℕ) (hk : ∀ b : β, (Finset.univ.filter (fun x => w x = b)).card = k)
    (Cset : Finset β) :
    (Finset.univ.filter (fun x => w x ∈ Cset)).card = Cset.card * k := by
  induction Cset using Finset.induction with
  | empty => simp
  | @insert b S hb ih =>
    have hunion : Finset.univ.filter (fun x => w x ∈ insert b S) =
        Finset.univ.filter (fun x => w x = b) ∪ Finset.univ.filter (fun x => w x ∈ S) := by
      ext x
      simp [Finset.mem_insert]
    have hdisj : Disjoint (Finset.univ.filter (fun x => w x = b))
        (Finset.univ.filter (fun x => w x ∈ S)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hb (hx1.2 ▸ hx2.2)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hk b, ih,
      Finset.card_insert_of_notMem hb, Nat.add_mul, Nat.one_mul, Nat.add_comm]

lemma exec_eq_fst_of_rowGrouped {n m : ℕ} {s t : Fin n → Fin m}
    (hst : ∃ π : Equiv.Perm (Fin n), s = t ∘ π)
    {p : List (Cell n m × Cell n m)} (hlen : p.length ≤ n)
    (hgrp : RowGrouped (cellRank n) (Exec (padded s t) p)) :
    Exec (padded s t) p = Prod.fst := by
  obtain ⟨π, rfl⟩ := hst
  let w : Cell n m → Fin m := Exec (padded (t ∘ π) t) p
  let σ_tot : Equiv.Perm (Cell n m) := (permOf p).trans (permOfActive t π)
  have hw_eq : ∀ x : Cell n m, w x = (σ_tot x).1 := by
    intro x
    change Exec (padded (t ∘ π) t) p x = _
    rw [Exec_eq_comp_permOf, Function.comp_apply, padded_eq_fst_permOfActive _ t π rfl]
    rfl
  have hfiber_card : ∀ c : Fin m,
      (Finset.univ.filter (fun x : Cell n m => w x = c)).card = 3 * n + 1 := by
    intro c
    have hbij : (Finset.univ.filter (fun x : Cell n m => w x = c)).card =
        (Finset.univ.filter (fun y : Cell n m => y.1 = c)).card := by
      refine Finset.card_bij (fun x _ => σ_tot x) ?_ (fun _ _ _ _ h => σ_tot.injective h) ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [← hw_eq x]; exact hx.2⟩
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨σ_tot.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ_tot.apply_symm_apply y⟩
        rw [hw_eq, σ_tot.apply_symm_apply]
        exact hy.2
    rw [hbij, card_row_eq]
  have hguard : ∀ c : Fin m, ∃ g : Cell n m, g.1 = c ∧ w g = c := by
    intro c
    let G : Finset (Cell n m) := Finset.univ.image (fun j : Fin (2 * n + 1) => (c, Sum.inr j))
    have hG_inj : Function.Injective (fun j : Fin (2 * n + 1) => ((c, Sum.inr j) : Cell n m)) := by
      intro j₁ j₂ h
      injection h with _ h2
      exact Sum.inr.inj h2
    have hG_card : G.card = 2 * n + 1 := by
      rw [Finset.card_image_of_injective _ hG_inj, Finset.card_univ, Fintype.card_fin]
    have htouch : (touched p).card < G.card := by
      have hct := card_touched_le p
      omega
    have hex : ∃ g ∈ G, g ∉ touched p := by
      by_contra hsub
      simp only [not_exists, not_and, not_not] at hsub
      have hle : G.card ≤ (touched p).card := Finset.card_le_card hsub
      omega
    obtain ⟨g, hgG, hgnot⟩ := hex
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hgG
    refine ⟨(c, Sum.inr j), rfl, ?_⟩
    change Exec (padded (t ∘ π) t) p (c, Sum.inr j) = c
    rw [Exec_eq_comp_permOf, Function.comp_apply, permOf_eq_self_of_notMem_touched hgnot]
    rfl
  have hblock_order : ∀ {c₁ c₂ : Fin m}, c₁ < c₂ →
      ∀ {x y : Cell n m}, w x = c₁ → w y = c₂ → cellIdx n m x < cellIdx n m y := by
    intro c₁ c₂ hc x y hx hy
    obtain ⟨g₁, hg₁row, hg₁w⟩ := hguard c₁
    obtain ⟨g₂, hg₂row, hg₂w⟩ := hguard c₂
    by_contra hle_not
    have hyx : cellIdx n m y ≤ cellIdx n m x := Nat.le_of_not_lt hle_not
    have hg12 : cellIdx n m g₁ ≤ cellIdx n m g₂ := by
      rw [← rowLE_iff_cellIdx_le]
      exact Or.inl (by rw [hg₁row, hg₂row]; exact hc)
    by_cases hxg2 : cellIdx n m x ≤ cellIdx n m g₂
    · have h1 : RowLE (cellRank n) y x := (rowLE_iff_cellIdx_le y x).mpr hyx
      have h2 : RowLE (cellRank n) x g₂ := (rowLE_iff_cellIdx_le x g₂).mpr hxg2
      have hwy : w y = w g₂ := by rw [hy, hg₂w]
      have heq := hgrp y x g₂ h1 h2 hwy
      change w x = w y at heq
      rw [hx, hy] at heq
      exact absurd heq (Fin.ne_of_lt hc)
    · have hg2x : cellIdx n m g₂ ≤ cellIdx n m x := Nat.le_of_lt (Nat.lt_of_not_ge hxg2)
      have h1 : RowLE (cellRank n) g₁ g₂ := (rowLE_iff_cellIdx_le g₁ g₂).mpr hg12
      have h2 : RowLE (cellRank n) g₂ x := (rowLE_iff_cellIdx_le g₂ x).mpr hg2x
      have hwg : w g₁ = w x := by rw [hg₁w, hx]
      have heq := hgrp g₁ g₂ x h1 h2 hwg
      change w g₂ = w g₁ at heq
      rw [hg₁w, hg₂w] at heq
      exact absurd heq.symm (Fin.ne_of_lt hc)
  have hcount_lt : ∀ c : Fin m,
      (Finset.univ.filter (fun y : Cell n m => w y < c)).card = c.val * (3 * n + 1) := by
    intro c
    let Cset : Finset (Fin m) := Finset.univ.filter (fun c' : Fin m => c' < c)
    have hfilt : Finset.univ.filter (fun y : Cell n m => w y < c) =
        Finset.univ.filter (fun y : Cell n m => w y ∈ Cset) := by
      ext y; simp [Cset]
    rw [hfilt, card_filter_mem_eq w (3 * n + 1) hfiber_card Cset]
    have hCset_card : Cset.card = c.val := by
      have hbij : Cset.card = (Finset.univ : Finset (Fin c.val)).card := by
        refine Finset.card_bij (fun c' hc' => ⟨c'.val, (Finset.mem_filter.mp hc').2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a₁ _ a₂ _ h
          exact Fin.ext (Fin.mk.inj h)
        · intro k _
          exact ⟨⟨k.val, k.isLt.trans c.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hCset_card]
  have hcount_gt : ∀ c : Fin m,
      (Finset.univ.filter (fun y : Cell n m => c < w y)).card = (m - 1 - c.val) * (3 * n + 1) := by
    intro c
    let Cset : Finset (Fin m) := Finset.univ.filter (fun c' : Fin m => c < c')
    have hfilt : Finset.univ.filter (fun y : Cell n m => c < w y) =
        Finset.univ.filter (fun y : Cell n m => w y ∈ Cset) := by
      ext y; simp [Cset]
    rw [hfilt, card_filter_mem_eq w (3 * n + 1) hfiber_card Cset]
    have hCset_card : Cset.card = m - 1 - c.val := by
      have hbij : Cset.card = (Finset.univ : Finset (Fin (m - 1 - c.val))).card := by
        refine Finset.card_bij (fun c' hc' => ⟨c'.val - (c.val + 1), by
            have := (Finset.mem_filter.mp hc').2
            have := c'.isLt
            omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a₁ ha₁ a₂ ha₂ h
          have ha₁' := (Finset.mem_filter.mp ha₁).2
          have ha₂' := (Finset.mem_filter.mp ha₂).2
          have hval := Fin.mk.inj h
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨c.val + 1 + k.val, by have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change c.val < c.val + 1 + k.val; omega⟩, ?_⟩
          apply Fin.ext
          dsimp
          omega
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hCset_card]
  funext x
  have hc_lt : (w x).val * (3 * n + 1) ≤ cellIdx n m x := by
    have hcard_le : (Finset.univ.filter (fun y : Cell n m => w y < w x)).card ≤
        (Finset.range (cellIdx n m x)).card := by
      refine Finset.card_le_card_of_injOn (cellIdx n m) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hblock_order hy.2 rfl rfl))
      · intro y₁ _ y₂ _ h
        exact cellIdx_injective n m h
    rw [hcount_lt (w x), Finset.card_range] at hcard_le
    exact hcard_le
  have hc_gt : cellIdx n m x < ((w x).val + 1) * (3 * n + 1) := by
    let target := (Finset.range (m * (3 * n + 1))).filter (fun idx => cellIdx n m x < idx)
    have hcard_le : (Finset.univ.filter (fun y : Cell n m => w x < w y)).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn (cellIdx n m) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (cellIdx_lt y), hblock_order hy.2 rfl rfl⟩)
      · intro y₁ _ y₂ _ h
        exact cellIdx_injective n m h
    have hrange_split : target.card + (Finset.range (cellIdx n m x + 1)).card =
        (Finset.range (m * (3 * n + 1))).card := by
      have hunion : target ∪ Finset.range (cellIdx n m x + 1) = Finset.range (m * (3 * n + 1)) := by
        ext z
        simp only [target, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        have hxlt := cellIdx_lt x
        omega
      have hdisj : Disjoint target (Finset.range (cellIdx n m x + 1)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [target, Finset.mem_filter, Finset.mem_range] at hz1 hz2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [Finset.card_range, Finset.card_range] at hrange_split
    rw [hcount_gt (w x)] at hcard_le
    have hmul : (m - 1 - (w x).val) * (3 * n + 1) + ((w x).val + 1) * (3 * n + 1) =
        m * (3 * n + 1) := by
      have hwlt : (w x).val + 1 ≤ m := (w x).isLt
      rw [← Nat.add_mul]
      rw [show (m - 1 - (w x).val) + ((w x).val + 1) = m by omega]
    omega
  have hx_rank : cellRank n x.2 < 3 * n + 1 := cellRank_lt x.2
  have hx_row_val : x.1.val = (w x).val := by
    unfold cellIdx at hc_lt hc_gt
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x.1.val * (3 * n + 1) + cellRank n x.2 < (x.1.val + 1) * (3 * n + 1) := by
        rw [Nat.add_mul x.1.val 1 (3 * n + 1), Nat.one_mul]
        exact Nat.add_lt_add_left hx_rank _
      have h2 : (x.1.val + 1) * (3 * n + 1) ≤ (w x).val * (3 * n + 1) :=
        Nat.mul_le_mul_right _ hlt
      omega
    · have h1 : ((w x).val + 1) * (3 * n + 1) ≤ x.1.val * (3 * n + 1) :=
        Nat.mul_le_mul_right _ hgt
      omega
  exact (Fin.ext hx_row_val).symm

def movedNonActive {n m : ℕ} (t : Fin n → Fin m) (σ : Equiv.Perm (Cell n m)) :
    Finset (Cell n m) :=
  Finset.univ.filter (fun x : Cell n m => (∀ i : Fin n, x ≠ activeCell t i) ∧ σ x ≠ x)

lemma splice_nonActive_aux {n m : ℕ} (s t : Fin n → Fin m) :
    ∀ c : ℕ, ∀ σ : Equiv.Perm (Cell n m), (movedNonActive t σ).card = c →
      padded s t ∘ σ = Prod.fst →
      ∃ τ : Equiv.Perm (Cell n m),
        padded s t ∘ τ = Prod.fst ∧
        numCycles σ ≤ numCycles τ ∧
        ∀ x : Cell n m, (∀ i : Fin n, x ≠ activeCell t i) → τ x = x := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro σ hc hpad
    by_cases hempty : movedNonActive t σ = ∅
    · refine ⟨σ, hpad, le_rfl, fun x hx => ?_⟩
      by_contra hne
      have hxmem : x ∈ movedNonActive t σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hne⟩
      rw [hempty] at hxmem
      exact Finset.notMem_empty _ hxmem
    · obtain ⟨d, hdmem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hdspec := Finset.mem_filter.mp hdmem
      have hd_na : ∀ i : Fin n, d ≠ activeCell t i := hdspec.2.1
      have hdv : d ≠ σ d := hdspec.2.2.symm
      let v := σ d
      let σ' := σ.trans (Equiv.swap d v)
      have hv_orb : v ∈ orbit σ d := (mem_orbit_iff σ d v).mpr ⟨1, rfl⟩
      have hcyc : numCycles σ' = numCycles σ + 1 := numCycles_swap_mul_of_mem σ hdv hv_orb
      have hpad_swap : ∀ y : Cell n m, padded s t (Equiv.swap d v y) = padded s t y := by
        intro y
        have hpd : padded s t d = d.1 := padded_nonActive s t hd_na
        have hpv : padded s t v = d.1 := by
          have := congrArg (fun f => f d) hpad
          exact this
        by_cases hyd : y = d
        · subst hyd; rw [Equiv.swap_apply_left, hpv, hpd]
        · by_cases hyv : y = v
          · subst hyv; rw [Equiv.swap_apply_right, hpd, hpv]
          · rw [Equiv.swap_apply_of_ne_of_ne hyd hyv]
      have hpad' : padded s t ∘ σ' = Prod.fst := by
        funext x
        simp only [Function.comp_apply, σ', Equiv.trans_apply, hpad_swap]
        exact congrArg (fun f => f x) hpad
      have hsub : movedNonActive t σ' ⊂ movedNonActive t σ := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨d, hdmem, ?_⟩
          intro hd'
          have := (Finset.mem_filter.mp hd').2.2
          apply this
          simp [σ', v]
        · intro x hx
          have hxspec := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxspec.2.1, ?_⟩
          intro hfix
          apply hxspec.2.2
          have hxd : x ≠ d := by
            rintro rfl
            apply hxspec.2.2
            simp [σ', v]
          have hxv : x ≠ v := by
            rintro rfl
            exact hxd (σ.injective hfix)
          simp only [σ', Equiv.trans_apply, hfix]
          exact Equiv.swap_apply_of_ne_of_ne hxd hxv
      have hcard_lt : (movedNonActive t σ').card < c := by
        rw [← hc]
        exact Finset.card_lt_card hsub
      obtain ⟨τ, hτpad, hτcyc, hτfix⟩ := ih (movedNonActive t σ').card hcard_lt σ' rfl hpad'
      exact ⟨τ, hτpad, by omega, hτfix⟩

lemma extract_active_list {n m : ℕ} {t : Fin n → Fin m} :
    ∀ q_cell : List (Cell n m × Cell n m),
      (∀ ab ∈ q_cell, (∃ i : Fin n, ab.1 = activeCell t i) ∧ (∃ j : Fin n, ab.2 = activeCell t j)) →
      ∃ q : List (Fin n × Fin n), q.length = q_cell.length ∧
        q.map (fun ab => (activeCell t ab.1, activeCell t ab.2)) = q_cell := by
  intro q_cell
  induction q_cell with
  | nil =>
    intro _
    exact ⟨[], rfl, rfl⟩
  | cons xy xs ih =>
    intro h
    have hxy := h xy (by simp)
    obtain ⟨i, hi⟩ := hxy.1
    obtain ⟨j, hj⟩ := hxy.2
    obtain ⟨q, hlen, hmap⟩ := ih (fun ab hab => h ab (List.mem_cons_of_mem _ hab))
    refine ⟨(i, j) :: q, by simp [hlen], ?_⟩
    simp only [List.map_cons, hmap, ← hi, ← hj]

lemma within_of_exec_eq_fst {n m k : ℕ} {s t : Fin n → Fin m}
    {p : List (Cell n m × Cell n m)} (hlen : p.length ≤ k)
    (heq : Exec (padded s t) p = Prod.fst) :
    Within s t k := by
  have hpad : padded s t ∘ permOf p = Prod.fst := by
    rw [← Exec_eq_comp_permOf]
    exact heq
  have hcard : Fintype.card (Cell n m) - numCycles (permOf p) ≤ k := by
    have h := card_le_numCycles_add_length p
    omega
  obtain ⟨τ, hτpad, hτcyc, hτfix⟩ :=
    splice_nonActive_aux s t (movedNonActive t (permOf p)).card (permOf p) rfl hpad
  obtain ⟨q_cell, hqlen, hqperm, hqmoved⟩ := exists_list_permOf_eq τ
  have hqcard : q_cell.length ≤ k := by
    have hle_cyc : Fintype.card (Cell n m) - numCycles τ ≤ Fintype.card (Cell n m) - numCycles (permOf p) := by
      omega
    omega
  have hactive : ∀ ab ∈ q_cell,
      (∃ i : Fin n, ab.1 = activeCell t i) ∧ (∃ j : Fin n, ab.2 = activeCell t j) := by
    intro ab hab
    obtain ⟨hm1, hm2⟩ := hqmoved ab hab
    have hex : ∀ z : Cell n m, τ z ≠ z → ∃ i : Fin n, z = activeCell t i := by
      intro z hz
      by_contra hno
      simp only [not_exists] at hno
      exact hz (hτfix z hno)
    exact ⟨hex ab.1 hm1, hex ab.2 hm2⟩
  obtain ⟨q, hlen_eq, hqmap⟩ := extract_active_list q_cell hactive
  refine ⟨q, by omega, ?_⟩
  have hExec_q : padded (Exec s q) t = Prod.fst := by
    rw [← Exec_padded_map, hqmap, Exec_eq_comp_permOf, hqperm, hτpad]
  funext i
  have h1 := congrArg (fun f => f (activeCell t i)) hExec_q
  rw [padded_activeCell] at h1
  exact h1

theorem reduction_iff {n m : ℕ} (s t : Fin n → Fin m) (hst : ∃ π : Equiv.Perm (Fin n), s = t ∘ π)
    (k : ℕ) (hk : k ≤ n) :
    (∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
        RowGrouped (cellRank n) (Exec (padded s t) p)) ↔ Within s t k := by
  constructor
  · rintro ⟨p, hlen, hgrp⟩
    exact within_of_exec_eq_fst hlen (exec_eq_fst_of_rowGrouped hst (hlen.trans hk) hgrp)
  · exact within_imp_rowGrouped

end Section3

end MO358849

theorem OMA.solution : type_of% @OMA.S_mo_358849.main := by
  refine ⟨fun w => MO358849.minimum_isLeast w, ?_⟩
  intro n m s t hst k hk
  exact ⟨MO358849.card_cell n m, MO358849.reduction_iff s t hst k hk⟩
