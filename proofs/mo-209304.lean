import OMAStatements.S_mo_209304

open scoped commutatorElement

namespace OMA.S_mo_209304

lemma initialError {G : Type*} [Group G] (x y : G) :
    target x y * (firstWord x y * secondWord x y)⁻¹ ∈ commutator G := by
  rw [← Abelianization.ker_of]
  change Abelianization.of (target x y * (firstWord x y * secondWord x y)⁻¹) = 1
  simp only [target, firstWord, secondWord, map_mul, map_inv, map_zpow, map_pow, mul_pow]
  group
  let a := Abelianization.of x
  let b := Abelianization.of y
  calc
    a * b ^ (-3 : ℤ) * a ^ (-3 : ℤ) * b ^ (3 : ℤ) * a ^ (2 : ℤ) =
        a * a ^ (-3 : ℤ) * a ^ (2 : ℤ) * (b ^ (-3 : ℤ) * b ^ (3 : ℤ)) := by ac_rfl
    _ = 1 := by group

/-- In a quotient where conjugation errors are central, the two corrections
move to the left of the current product of conjugates. -/
lemma correction {G : Type*} [Group G] (b₁ b₂ u v k l : G)
    (h₂ : ⁅l, v * b₂ * v⁻¹⁆ ∈ Subgroup.center G) :
    (k * u) * b₁ * (k * u)⁻¹ * ((l * v) * b₂ * (l * v)⁻¹) =
      (⁅k, u * b₁ * u⁻¹⁆ * ⁅l, v * b₂ * v⁻¹⁆) *
        ((u * b₁ * u⁻¹) * (v * b₂ * v⁻¹)) := by
  have hc (a b : G) : a * b * a⁻¹ = ⁅a, b⁆ * b := by rw [commutatorElement_def]; group
  have hk : (k * u) * b₁ * (k * u)⁻¹ = k * (u * b₁ * u⁻¹) * k⁻¹ := by group
  have hl : (l * v) * b₂ * (l * v)⁻¹ = l * (v * b₂ * v⁻¹) * l⁻¹ := by group
  rw [hk, hl, hc k, hc l]
  rw [mul_assoc, ← mul_assoc (u * b₁ * u⁻¹),
    (Subgroup.mem_center_iff.mp h₂) (u * b₁ * u⁻¹)]
  simp only [mul_assoc]

local instance centerCommGroup {G : Type*} [Group G] :
    CommGroup ↥(Subgroup.center G) :=
  { (inferInstance : Group ↥(Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext ((Subgroup.mem_center_iff.mp b.property) a) }

section CentralStep
variable {G : Type*} [Group G] (K : Subgroup G)
variable (hcentral : ∀ k ∈ K, ∀ g : G, ⁅k, g⁆ ∈ Subgroup.center G)

def leftErrors (b : G) : K →* Subgroup.center G where
  toFun k := ⟨⁅(k : G), b⁆, hcentral k k.property b⟩
  map_one' := by apply Subtype.ext; exact commutatorElement_one_left (g := b)
  map_mul' k l := by
    apply Subtype.ext
    change ⁅(k : G) * (l : G), b⁆ = ⁅(k : G), b⁆ * ⁅(l : G), b⁆
    rw [commutatorElement_mul_left_eq_conj_mul,
      (Subgroup.mem_center_iff.mp (hcentral l l.property b)) k]
    have hcomm := (Subgroup.mem_center_iff.mp (hcentral k k.property b)) ⁅(l : G), b⁆
    calc
      _ = ⁅(l : G), b⁆ * ⁅(k : G), b⁆ := by group
      _ = _ := hcomm

def rightErrors (k : K) : G →* Subgroup.center G where
  toFun g := ⟨⁅(k : G), g⁆, hcentral k k.property g⟩
  map_one' := by apply Subtype.ext; exact commutatorElement_one_right (g := (k : G))
  map_mul' g h := by
    apply Subtype.ext
    change ⁅(k : G), g * h⁆ = ⁅(k : G), g⁆ * ⁅(k : G), h⁆
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc (⁅(k : G), g⁆),
      (Subgroup.mem_center_iff.mp (hcentral k k.property h)) g]
    group

include hcentral in
set_option maxHeartbeats 600000 in
theorem collectCentralErrors (b₁ b₂ : G) (hgen : Subgroup.closure {b₁, b₂} ⊔ commutator G = ⊤)
    (c : G) (hc : c ∈ ⁅K, (⊤ : Subgroup G)⁆) :
    ∃ (u v : K), ⁅(u : G), b₁⁆ * ⁅(v : G), b₂⁆ = c := by
  let S := (leftErrors K hcentral b₁).range ⊔ (leftErrors K hcentral b₂).range
  have hp : ⁅K, (⊤ : Subgroup G)⁆ ≤ S.map (Subgroup.center G).subtype := by
    apply Subgroup.commutator_le.mpr
    intro k hk g _
    refine ⟨rightErrors K hcentral ⟨k, hk⟩ g, ?_, rfl⟩
    let h := rightErrors K hcentral ⟨k, hk⟩
    have hbound : Subgroup.closure {b₁, b₂} ≤ S.comap h := by
      apply (Subgroup.closure_le _).mpr
      intro a ha
      rcases (Set.mem_insert_iff.mp ha) with he | he
      · subst a
        exact Subgroup.mem_sup_left ⟨⟨k, hk⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at he
        subst a
        exact Subgroup.mem_sup_right ⟨⟨k, hk⟩, rfl⟩
    have hcomm : commutator G ≤ S.comap h := by
      intro a ha
      change h a ∈ S
      rw [show h a = 1 from MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker h ha)]
      exact S.one_mem
    apply sup_le hbound hcomm
    rw [hgen]
    exact Subgroup.mem_top g
  obtain ⟨z, hz, rfl⟩ := hp hc
  change z ∈ (leftErrors K hcentral b₁).range ⊔ (leftErrors K hcentral b₂).range at hz
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Subgroup.mem_sup.mp hz
  exact ⟨u, v, congrArg Subtype.val huv⟩

end CentralStep

set_option maxHeartbeats 1000000 in
theorem liftCorrection {G : Type*} [Group G] (a b₁ b₂ u v : G)
    (hgen : Subgroup.closure {b₁, b₂} ⊔ commutator G = ⊤)
    (n : ℕ) (herr : a * (conjugateProduct b₁ b₂ u v)⁻¹ ∈ lower (n + 1)) :
    ∃ k ∈ (lower n : Subgroup G), ∃ l ∈ (lower n : Subgroup G),
      a * (conjugateProduct b₁ b₂ (k * u) (l * v))⁻¹ ∈ lower (n + 2) := by
  let L : Subgroup G := lower (n + 2)
  let q := QuotientGroup.mk' L
  let K := (lower n : Subgroup G).map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hmapTop : (⊤ : Subgroup G).map q = ⊤ := Subgroup.map_top_of_surjective _ hq
  have hcentral : ∀ k ∈ K, ∀ g : G ⧸ L, ⁅k, g⁆ ∈ Subgroup.center (G ⧸ L) := by
    rintro _ ⟨k, hk, rfl⟩ g
    obtain ⟨g, rfl⟩ := hq g
    apply Subgroup.mem_center_iff.mpr
    intro h
    obtain ⟨h, rfl⟩ := hq h
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement, ← map_commutatorElement, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk']
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator hk (Subgroup.mem_top g)) (Subgroup.mem_top h)
  have hgen' : Subgroup.closure {q b₁, q b₂} ⊔ commutator (G ⧸ L) = ⊤ := by
    have h := congrArg (Subgroup.map q) hgen
    rw [Subgroup.map_sup, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      show commutator G = ⁅(⊤ : Subgroup G), ⊤⁆ from rfl, Subgroup.map_commutator,
      hmapTop] at h
    exact h
  have hm : q (a * (conjugateProduct b₁ b₂ u v)⁻¹) ∈ ⁅K, (⊤ : Subgroup (G ⧸ L))⁆ := by
    rw [← hmapTop, ← Subgroup.map_commutator]
    exact Subgroup.mem_map_of_mem _ herr
  obtain ⟨k', l', hc⟩ := collectCentralErrors K hcentral (q b₁) (q b₂) hgen' _ hm
  obtain ⟨k, hk, hqk⟩ := k'.property
  obtain ⟨l, hl, hql⟩ := l'.property
  have hcor (z b : G ⧸ L) (w : K) :
      ⁅(w : G ⧸ L), z * b * z⁻¹⁆ = ⁅(w : G ⧸ L), b⁆ := by
    have h := congrArg Subtype.val
      (show rightErrors K hcentral w (z * b * z⁻¹) = rightErrors K hcentral w b by
        rw [map_mul, map_mul, map_inv, mul_comm (rightErrors K hcentral w z), mul_assoc,
          mul_inv_cancel, mul_one])
    exact h
  refine ⟨k, hk, l, hl, ?_⟩
  change _ ∈ L
  rw [← QuotientGroup.ker_mk' L, MonoidHom.mem_ker, map_mul, map_inv]
  apply mul_inv_eq_one.mpr
  change q a = q _
  have H := correction (q b₁) (q b₂) (q u) (q v) (q k) (q l)
    (hcentral _ (Subgroup.mem_map_of_mem q hl) _)
  simp only [conjugateProduct, map_mul, map_inv] at H hc ⊢
  rw [H, hqk, hql, hcor, hcor]
  have he := congrArg (fun z => z * (q (conjugateProduct b₁ b₂ u v))) hc
  simp only [conjugateProduct, map_mul, map_inv] at he
  calc
    _ = (q a * (q u * q b₁ * (q u)⁻¹ * (q v * q b₂ * (q v)⁻¹))⁻¹) *
      (q u * q b₁ * (q u)⁻¹ * (q v * q b₂ * (q v)⁻¹)) := by group
    _ = _ := he.symm

theorem simultaneousApproximants {G : Type*} [Group G] (a b₁ b₂ : G)
    (hgen : Subgroup.closure {b₁, b₂} ⊔ commutator G = ⊤)
    (hinitial : a * (b₁ * b₂)⁻¹ ∈ commutator G) :
    ∃ S : ℕ → G × G, S 0 = (1, 1) ∧
      (∀ n, a * (conjugateProduct b₁ b₂ (S n).1 (S n).2)⁻¹ ∈ lower (n + 1)) ∧
      ∀ n, (S (n + 1)).1 * (S n).1⁻¹ ∈ lower n ∧
        (S (n + 1)).2 * (S n).2⁻¹ ∈ lower n := by
  classical
  let D (n : ℕ) := {z : G × G //
    a * (conjugateProduct b₁ b₂ z.1 z.2)⁻¹ ∈ lower (n + 1)}
  let start : D 0 := ⟨(1, 1), by
    change a * (conjugateProduct b₁ b₂ 1 1)⁻¹ ∈ commutator G
    simpa [conjugateProduct] using hinitial⟩
  have next (n : ℕ) (z : D n) :
      ∃ w : D (n+1), w.val.1 * z.val.1⁻¹ ∈ lower n ∧
        w.val.2 * z.val.2⁻¹ ∈ lower n := by
    obtain ⟨k, hk, l, hl, herror⟩ :=
      liftCorrection a b₁ b₂ z.val.1 z.val.2 hgen n z.property
    exact ⟨⟨(k * z.val.1, l * z.val.2), herror⟩, by simpa using hk, by simpa using hl⟩
  let s (n : ℕ) : D n := Nat.rec start (fun n z => (next n z).choose) n
  refine ⟨fun n => (s n).val, rfl, fun n => (s n).property, ?_⟩
  intro n
  exact (next n (s n)).choose_spec

theorem wordsGenerateAbelian :
    Subgroup.closure {firstWord x y, secondWord x y} ⊔ commutator F = ⊤ := by
  let B := Subgroup.closure {firstWord x y, secondWord x y} ⊔ commutator F
  have h₁ : firstWord x y ∈ B := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
  have h₂ : secondWord x y ∈ B := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
  let ab := Abelianization.of (G := F)
  let a := ab x
  let b := ab y
  have hx : ab ((firstWord x y) ^ (-5 : ℤ) * (secondWord x y) ^ (-3 : ℤ)) = ab x := by
    simp only [firstWord, secondWord, map_mul, map_zpow, map_pow, mul_pow, mul_zpow]
    change (a ^ (-2 : ℤ)) ^ (-5 : ℤ) * (b ^ (-3 : ℤ)) ^ (-5 : ℤ) *
      ((a ^ (-2 : ℤ)) ^ (-3 : ℤ) * ((a ^ (5 : ℕ)) ^ (-3 : ℤ) * (b ^ (5 : ℕ)) ^ (-3 : ℤ))) = a
    calc
      _ = ((a ^ (-2 : ℤ)) ^ (-5 : ℤ) * (a ^ (-2 : ℤ)) ^ (-3 : ℤ) * (a ^ (5 : ℕ)) ^ (-3 : ℤ)) *
        ((b ^ (-3 : ℤ)) ^ (-5 : ℤ) * (b ^ (5 : ℕ)) ^ (-3 : ℤ)) := by ac_rfl
      _ = a := by group
  have hy : ab ((firstWord x y) ^ (3 : ℤ) * (secondWord x y) ^ (2 : ℤ)) = ab y := by
    simp only [firstWord, secondWord, map_mul, map_zpow, map_pow, mul_pow, mul_zpow]
    change (a ^ (-2 : ℤ)) ^ (3 : ℤ) * (b ^ (-3 : ℤ)) ^ (3 : ℤ) *
      ((a ^ (-2 : ℤ)) ^ (2 : ℤ) * ((a ^ (5 : ℕ)) ^ (2 : ℤ) * (b ^ (5 : ℕ)) ^ (2 : ℤ))) = b
    rw [show (a ^ (-2 : ℤ)) ^ (3 : ℤ) * (b ^ (-3 : ℤ)) ^ (3 : ℤ) *
      ((a ^ (-2 : ℤ)) ^ (2 : ℤ) * ((a ^ (5 : ℕ)) ^ (2 : ℤ) * (b ^ (5 : ℕ)) ^ (2 : ℤ))) =
      ((a ^ (-2 : ℤ)) ^ (3 : ℤ) * (a ^ (-2 : ℤ)) ^ (2 : ℤ) * (a ^ (5 : ℕ)) ^ (2 : ℤ)) *
        ((b ^ (-3 : ℤ)) ^ (3 : ℤ) * (b ^ (5 : ℕ)) ^ (2 : ℤ)) by ac_rfl]
    group
  have hmem (z w : F) (hw : w ∈ B) (he : ab w = ab z) : z ∈ B := by
    have hd : z * w⁻¹ ∈ commutator F := by
      rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv]
      change ab z * (ab w)⁻¹ = 1
      rw [he, mul_inv_cancel]
    simpa using B.mul_mem (Subgroup.mem_sup_right hd) hw
  have xB : x ∈ B := hmem _ _ (B.mul_mem (B.zpow_mem h₁ _) (B.zpow_mem h₂ _)) hx
  have yB : y ∈ B := hmem _ _ (B.mul_mem (B.zpow_mem h₁ _) (B.zpow_mem h₂ _)) hy
  apply top_unique
  rw [← FreeGroup.closure_range_of Bool]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z, rfl⟩
  cases z
  · exact xB
  · exact yB

theorem lower_bounded {p : ℕ} (hp : p.Prime) (I : FinitePQuotient p) :
    ∃ n, (lower n : Subgroup F) ≤ I.kernel := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (F ⧸ I.kernel) := I.finite
  let : Group.IsNilpotent (F ⧸ I.kernel) := I.pGroup.isNilpotent
  let π := I.project
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  let n := Group.nilpotencyClass (F ⧸ I.kernel)
  refine ⟨n, ?_⟩
  have hm : (lower n : Subgroup F).map π = ⊥ := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ hsurj,
      Subgroup.lowerCentralSeries_nilpotencyClass]
  intro a ha
  have ha' : π a ∈ (⊥ : Subgroup (F ⧸ I.kernel)) := hm ▸ Subgroup.mem_map_of_mem π ha
  exact (QuotientGroup.eq_one_iff a).mp (Subgroup.mem_bot.mp ha')

theorem howieSolution (p : ℕ) (hp : p.Prime) :
    ∃ (S : ℕ → F × F) (u v : ProPElement p),
      S 0 = (1, 1) ∧
      (∀ n, target x y *
          (conjugateProduct (firstWord x y) (secondWord x y) (S n).1 (S n).2)⁻¹ ∈
        lower (n + 1)) ∧
      (∀ n, (S (n + 1)).1 * (S n).1⁻¹ ∈ lower n ∧
        (S (n + 1)).2 * (S n).2⁻¹ ∈ lower n) ∧
      ∀ I : FinitePQuotient p,
        I.project (target x y) =
          conjugateProduct (I.project (firstWord x y)) (I.project (secondWord x y))
            (u.val I) (v.val I) ∧
        ∃ N : ℕ, ∀ m ≥ N, I.project (S m).1 = u.val I ∧ I.project (S m).2 = v.val I := by
  classical
  obtain ⟨S, hstart, herr, hstep⟩ := simultaneousApproximants _ _ _
    wordsGenerateAbelian (initialError x y)
  choose cut hcut using lower_bounded hp
  have stable (I : FinitePQuotient p) (m : ℕ) (hm : cut I ≤ m) :
      I.project (S m).1 = I.project (S (cut I)).1 ∧
      I.project (S m).2 = I.project (S (cut I)).2 := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ n hn ih =>
      have hmem : (lower n : Subgroup F) ≤ I.kernel :=
        ((⊤ : Subgroup F).lowerCentralSeries_antitone hn).trans (hcut I)
      obtain ⟨h₁, h₂⟩ := hstep n
      constructor
      · rw [← ih.1]
        have H : I.project ((S (n+1)).1 * (S n).1⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hmem h₁)
        rw [map_mul, map_inv, mul_inv_eq_one] at H
        exact H
      · rw [← ih.2]
        have H : I.project ((S (n+1)).2 * (S n).2⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hmem h₂)
        rw [map_mul, map_inv, mul_inv_eq_one] at H
        exact H
  let u : ProPElement p := ⟨fun I => I.project (S (cut I)).1, by
    intro I J h
    change I.transition J h (I.project (S (cut I)).1) = J.project (S (cut J)).1
    rw [← (stable I (max (cut I) (cut J)) (le_max_left _ _)).1,
      ← (stable J (max (cut I) (cut J)) (le_max_right _ _)).1]
    rfl⟩
  let v : ProPElement p := ⟨fun I => I.project (S (cut I)).2, by
    intro I J h
    change I.transition J h (I.project (S (cut I)).2) = J.project (S (cut J)).2
    rw [← (stable I (max (cut I) (cut J)) (le_max_left _ _)).2,
      ← (stable J (max (cut I) (cut J)) (le_max_right _ _)).2]
    rfl⟩
  refine ⟨S, u, v, hstart, herr, hstep, fun I => ⟨?_, ⟨cut I, stable I⟩⟩⟩
  have hh := ((⊤ : Subgroup F).lowerCentralSeries_antitone (Nat.le_succ (cut I))).trans (hcut I)
  have H : I.project (target x y *
      (conjugateProduct (firstWord x y) (secondWord x y)
        (S (cut I)).1 (S (cut I)).2)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hh (herr (cut I)))
  rw [map_mul, map_inv, mul_inv_eq_one] at H
  simpa [u, v, conjugateProduct] using H

end OMA.S_mo_209304

open OMA.S_mo_209304

theorem OMA.solution : type_of% @OMA.S_mo_209304.main := howieSolution
