import OMAReductions.R_arxiv_2610_37334_R1

namespace EvettsWalks

open OMA.S_arxiv_2610_37334

theorem exists_normal_abelian_finiteIndex {G : Type} [Group G] (hva : VirtuallyAbelian G) :
    ∃ A : Subgroup G, A.Normal ∧ Finite (G ⧸ A) ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
  obtain ⟨H, hfi, hcommH⟩ := hva
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hfi.index_ne_zero
  let ρ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  let A : Subgroup G := ρ.ker
  have hnorm : A.Normal := ρ.normal_ker
  have hfin : Finite (G ⧸ A) := Finite.of_injective _ (QuotientGroup.kerLift_injective ρ)
  have hAH : A ≤ H := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have h1 : ρ g (QuotientGroup.mk (s := H) 1) = QuotientGroup.mk (s := H) 1 := by
      rw [hg]; rfl
    change QuotientGroup.mk (s := H) (g * 1) = QuotientGroup.mk (s := H) 1 at h1
    rw [mul_one, QuotientGroup.eq] at h1
    have hg_inv : g⁻¹ ∈ H := by simpa using h1
    exact inv_mem_iff.mp hg_inv
  refine ⟨A, hnorm, hfin, fun x hx y hy => ?_⟩
  exact congrArg Subtype.val (hcommH ⟨x, hAH hx⟩ ⟨y, hAH hy⟩)

noncomputable def secMap {G : Type} [Group G] (A : Subgroup G) [A.Normal] [DecidableEq (G ⧸ A)]
    (q : G ⧸ A) : G :=
  if q = 1 then 1 else Classical.choose (QuotientGroup.mk'_surjective A q)

theorem secMap_one {G : Type} [Group G] (A : Subgroup G) [A.Normal] [DecidableEq (G ⧸ A)] :
    secMap A 1 = 1 := by
  simp [secMap]

theorem mk_secMap {G : Type} [Group G] (A : Subgroup G) [A.Normal] [DecidableEq (G ⧸ A)]
    (q : G ⧸ A) : QuotientGroup.mk' A (secMap A q) = q := by
  unfold secMap
  split_ifs with hq
  · subst hq; simp
  · exact Classical.choose_spec (QuotientGroup.mk'_surjective A q)

def walkEnd {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G} :
    G ⧸ A → List ↥S → G ⧸ A
  | q, [] => q
  | q, s :: tl => walkEnd A (q * QuotientGroup.mk' A s.1) tl

@[simp]
theorem walkEnd_nil {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G} (q : G ⧸ A) :
    walkEnd A q ([] : List ↥S) = q := rfl

@[simp]
theorem walkEnd_cons {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G}
    (q : G ⧸ A) (s : ↥S) (tl : List ↥S) :
    walkEnd A q (s :: tl) = walkEnd A (q * QuotientGroup.mk' A s.1) tl := rfl

theorem walkEnd_append {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G}
    (q : G ⧸ A) (l₁ l₂ : List ↥S) :
    walkEnd A q (l₁ ++ l₂) = walkEnd A (walkEnd A q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons s _ ih => exact ih (q * QuotientGroup.mk' A s.1)

theorem walkEnd_eq_mul {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G}
    (q : G ⧸ A) (l : List ↥S) :
    walkEnd A q l = q * QuotientGroup.mk' A (l.map Subtype.val).prod := by
  induction l generalizing q with
  | nil => simp [walkEnd]
  | cons s _ ih =>
    simp only [walkEnd, List.map_cons, List.prod_cons, map_mul]
    rw [ih, mul_assoc]

def walkCounts {G : Type} [Group G] (A : Subgroup G) [A.Normal] [DecidableEq (G ⧸ A)]
    [DecidableEq G] {S : Finset G} : G ⧸ A → List ↥S → ((G ⧸ A) × ↥S → ℕ)
  | _, [] => 0
  | q, s :: tl => Pi.single (q, s) 1 + walkCounts A (q * QuotientGroup.mk' A s.1) tl

theorem walkCounts_append {G : Type} [Group G] (A : Subgroup G) [A.Normal] [DecidableEq (G ⧸ A)]
    [DecidableEq G] {S : Finset G} (q : G ⧸ A) (l₁ l₂ : List ↥S) :
    walkCounts A q (l₁ ++ l₂) = walkCounts A q l₁ + walkCounts A (walkEnd A q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => simp [walkCounts, walkEnd]
  | cons s _ ih =>
    simp only [List.cons_append, walkCounts, walkEnd]
    rw [ih, add_assoc]

theorem sum_walkCounts {G : Type} [Group G] (A : Subgroup G) [A.Normal] [Fintype (G ⧸ A)]
    [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G} (q : G ⧸ A) (l : List ↥S) :
    ∑ e : (G ⧸ A) × ↥S, walkCounts A q l e = l.length := by
  induction l generalizing q with
  | nil => simp [walkCounts]
  | cons s _ ih =>
    simp only [walkCounts, Pi.add_apply, Finset.sum_add_distrib, List.length_cons]
    have hsingle : ∑ e : (G ⧸ A) × ↥S, (Pi.single (q, s) 1 : (G ⧸ A) × ↥S → ℕ) e = 1 := by
      rw [Finset.sum_eq_single (q, s)]
      · simp
      · intro e _ he; exact Pi.single_eq_of_ne he 1
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, ih, add_comm]

noncomputable def schreierLabel {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [DecidableEq (G ⧸ A)] {S : Finset G} (e : (G ⧸ A) × ↥S) : A :=
  ⟨secMap A e.1 * e.2.1 * (secMap A (e.1 * QuotientGroup.mk' A e.2.1))⁻¹, by
    have h : QuotientGroup.mk' A
        (secMap A e.1 * e.2.1 * (secMap A (e.1 * QuotientGroup.mk' A e.2.1))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, mk_secMap, mk_secMap, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp h⟩

-- Commutative product indexed by a list (avoids needing a CommGroup instance on ↥A)
def prodPowList {G : Type} [Group G] {A : Subgroup G} {ι : Type}
    (f : ι → A) (exp : ι → ℕ) : List ι → A
  | [] => 1
  | i :: tl => f i ^ exp i * prodPowList f exp tl

theorem prodPowList_zero {G : Type} [Group G] {A : Subgroup G} {ι : Type}
    (f : ι → A) (L : List ι) : prodPowList f 0 L = 1 := by
  induction L with
  | nil => rfl
  | cons _ tl ih => simp [prodPowList, ih]

theorem prodPowList_add {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {ι : Type}
    (f : ι → A) (e₁ e₂ : ι → ℕ) (L : List ι) :
    prodPowList f (e₁ + e₂) L = prodPowList f e₁ L * prodPowList f e₂ L := by
  have hcomm : ∀ a b : A, a * b = b * a := fun a b => Subtype.ext (hcommA a.1 a.2 b.1 b.2)
  induction L with
  | nil => simp [prodPowList]
  | cons i tl ih =>
    simp only [prodPowList, Pi.add_apply, pow_add, ih]
    calc f i ^ e₁ i * f i ^ e₂ i * (prodPowList f e₁ tl * prodPowList f e₂ tl)
      _ = f i ^ e₁ i * (f i ^ e₂ i * prodPowList f e₁ tl) * prodPowList f e₂ tl := by group
      _ = f i ^ e₁ i * (prodPowList f e₁ tl * f i ^ e₂ i) * prodPowList f e₂ tl := by
        rw [hcomm (f i ^ e₂ i) (prodPowList f e₁ tl)]
      _ = (f i ^ e₁ i * prodPowList f e₁ tl) * (f i ^ e₂ i * prodPowList f e₂ tl) := by group

theorem prodPowList_single {G : Type} [Group G] {A : Subgroup G} {ι : Type} [DecidableEq ι]
    (f : ι → A) (i₀ : ι) :
    ∀ {L : List ι}, L.Nodup → i₀ ∈ L → prodPowList f (Pi.single i₀ 1) L = f i₀
  | [], _, hmem => by simp at hmem
  | i :: tl, hnodup, hmem => by
    rw [List.nodup_cons] at hnodup
    rw [List.mem_cons] at hmem
    simp only [prodPowList]
    rcases hmem with h_eq | hmem
    · subst h_eq
      have hzero : prodPowList f (Pi.single i₀ 1) tl = 1 := by
        have htl_eq : ∀ j ∈ tl, (Pi.single i₀ 1 : ι → ℕ) j = 0 := fun j hj =>
          Pi.single_eq_of_ne (fun h : j = i₀ => hnodup.1 (h ▸ hj)) 1
        clear hnodup
        induction tl with
        | nil => rfl
        | cons j tl' ih' =>
          simp only [prodPowList, htl_eq j List.mem_cons_self, pow_zero, one_mul]
          exact ih' (fun k hk => htl_eq k (List.mem_cons_of_mem _ hk))
      rw [Pi.single_eq_same, pow_one, hzero, mul_one]
    · have hne : i ≠ i₀ := fun h => hnodup.1 (h ▸ hmem)
      rw [Pi.single_eq_of_ne hne 1, pow_zero, one_mul]
      exact prodPowList_single f i₀ hnodup.2 hmem

theorem telescoping_prod {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) [DecidableEq (G ⧸ A)] [DecidableEq G]
    {S : Finset G} (enumE : List ((G ⧸ A) × ↥S)) (hnodup : enumE.Nodup)
    (hfull : ∀ e : (G ⧸ A) × ↥S, e ∈ enumE) (q : G ⧸ A) (l : List ↥S) :
    ((prodPowList (schreierLabel A) (walkCounts A q l) enumE : A) : G) *
      secMap A (walkEnd A q l) = secMap A q * (l.map Subtype.val).prod := by
  induction l generalizing q with
  | nil =>
    simp [walkCounts, walkEnd, prodPowList_zero]
  | cons s tl ih =>
    simp only [walkCounts, walkEnd, List.map_cons, List.prod_cons]
    rw [prodPowList_add hcommA, prodPowList_single (schreierLabel A) (q, s) hnodup (hfull (q, s)),
      Subgroup.coe_mul, mul_assoc, ih]
    change (secMap A q * s.1 * (secMap A (q * QuotientGroup.mk' A s.1))⁻¹) *
      (secMap A (q * QuotientGroup.mk' A s.1) * (tl.map Subtype.val).prod) =
        secMap A q * (s.1 * (tl.map Subtype.val).prod)
    group

theorem exists_subtypeList_of_mem_closure {G : Type} [Group G] {S : Finset G}
    (hsym : ∀ a ∈ S, a⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ l : List ↥S, (l.map Subtype.val).prod = g := by
  let P : Subgroup G :=
    { carrier := {x | ∃ l : List ↥S, (l.map Subtype.val).prod = x}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro a b ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ ++ l₂, by simp⟩
      inv_mem' := by
        rintro a ⟨l, rfl⟩
        refine ⟨l.reverse.map (fun s => ⟨s.1⁻¹, hsym s.1 s.2⟩), ?_⟩
        induction l with
        | nil => simp
        | cons s tl ih =>
          rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]
          simp [mul_inv_rev] }
  have hle : Subgroup.closure (S : Set G) ≤ P := by
    rw [Subgroup.closure_le]
    intro s hs
    exact ⟨[⟨s, hs⟩], by simp⟩
  rw [hgen] at hle
  exact hle (Subgroup.mem_top g)

/-! ### Loop erasure & Eulerian walk characterization -/

def walkSrcs {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G} :
    G ⧸ A → List ↥S → List (G ⧸ A)
  | _, [] => []
  | q, s :: tl => q :: walkSrcs A (q * QuotientGroup.mk' A s.1) tl

theorem mem_walkSrcs_split {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G}
    (q u : G ⧸ A) (l : List ↥S) (hu : u ∈ walkSrcs A q l) :
    ∃ l₁ l₂ : List ↥S, l = l₁ ++ l₂ ∧ walkEnd A q l₁ = u := by
  induction l generalizing q with
  | nil => simp [walkSrcs] at hu
  | cons s tl ih =>
    simp only [walkSrcs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨[], s :: tl, rfl, rfl⟩
    · obtain ⟨l₁, l₂, rfl, hend⟩ := ih (q * QuotientGroup.mk' A s.1) hu
      exact ⟨s :: l₁, l₂, rfl, hend⟩

theorem walkCounts_le_count_walkSrcs {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G} (q : G ⧸ A) (l : List ↥S)
    (e : (G ⧸ A) × ↥S) : walkCounts A q l e ≤ (walkSrcs A q l).count e.1 := by
  induction l generalizing q with
  | nil => simp [walkCounts, walkSrcs]
  | cons s tl ih =>
    simp only [walkCounts, walkSrcs, Pi.add_apply]
    have htl := ih (q * QuotientGroup.mk' A s.1)
    by_cases hq : e.1 = q
    · rw [← hq] at htl ⊢
      rw [List.count_cons_self]
      have hsingle : (Pi.single (e.1, s) 1 : (G ⧸ A) × ↥S → ℕ) e ≤ 1 := by
        by_cases he : e = (e.1, s)
        · rw [he, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne he 1]; omega
      omega
    · rw [List.count_cons_of_ne (Ne.symm hq)]
      have hsingle : (Pi.single (q, s) 1 : (G ⧸ A) × ↥S → ℕ) e = 0 :=
        Pi.single_eq_of_ne (fun h => hq (congrArg Prod.fst h)) 1
      omega

theorem exists_simple_walk {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G} :
    ∀ (n : ℕ) (q : G ⧸ A) (l : List ↥S), l.length ≤ n →
      ∃ l' : List ↥S, l'.length ≤ l.length ∧ walkEnd A q l' = walkEnd A q l ∧
        (∀ e, walkCounts A q l' e ≤ walkCounts A q l e) ∧ (walkSrcs A q l').Nodup := by
  intro n
  induction n with
  | zero =>
    intro q l hl
    cases l with
    | nil => exact ⟨[], le_rfl, rfl, fun _ => le_rfl, List.nodup_nil⟩
    | cons _ _ => simp at hl
  | succ n ih =>
    intro q l hl
    cases l with
    | nil => exact ⟨[], le_rfl, rfl, fun _ => le_rfl, List.nodup_nil⟩
    | cons s tl =>
      have hlen_cons : (s :: tl).length = tl.length + 1 := rfl
      rw [hlen_cons] at hl
      let q₁ := q * QuotientGroup.mk' A s.1
      obtain ⟨tl', hlen', hend', hcnt', hnodup'⟩ := ih q₁ tl (by omega)
      by_cases hmem : q ∈ walkSrcs A q₁ tl'
      · obtain ⟨l₁, l₂, hsplit, hend₁⟩ := mem_walkSrcs_split A q₁ q tl' hmem
        have hl₂_len : l₂.length ≤ tl'.length := by
          have := congrArg List.length hsplit
          rw [List.length_append] at this
          omega
        obtain ⟨l'', hlen'', hend'', hcnt'', hnodup''⟩ := ih q l₂ (by omega)
        refine ⟨l'', by rw [hlen_cons]; omega, ?_, fun e => ?_, hnodup''⟩
        · rw [hend'']
          have h1 : walkEnd A q (s :: tl) = walkEnd A q₁ tl' := hend'.symm
          rw [h1, hsplit, walkEnd_append, hend₁]
        · calc walkCounts A q l'' e
            _ ≤ walkCounts A q l₂ e := hcnt'' e
            _ ≤ walkCounts A q₁ l₁ e + walkCounts A q l₂ e := Nat.le_add_left _ _
            _ = walkCounts A q₁ (l₁ ++ l₂) e := by
              rw [walkCounts_append, hend₁, Pi.add_apply]
            _ = walkCounts A q₁ tl' e := by rw [← hsplit]
            _ ≤ walkCounts A q₁ tl e := hcnt' e
            _ ≤ walkCounts A q (s :: tl) e := by
              simp only [walkCounts, Pi.add_apply]; exact Nat.le_add_left _ _
      · refine ⟨s :: tl', by simp [hlen'], hend', fun e => ?_, ?_⟩
        · simp only [walkCounts, Pi.add_apply]
          exact Nat.add_le_add_left (hcnt' e) _
        · simp only [walkSrcs, List.nodup_cons]
          exact ⟨hmem, hnodup'⟩

def isBalanced {G : Type} [Group G] (A : Subgroup G) [A.Normal] [Fintype (G ⧸ A)]
    [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G}
    (q₀ q₁ : G ⧸ A) (x : (G ⧸ A) × ↥S → ℕ) : Prop :=
  ∀ u : G ⧸ A,
    (∑ s : ↥S, x (u, s)) + (if u = q₁ then 1 else 0) =
    (∑ e ∈ Finset.univ.filter (fun e : (G ⧸ A) × ↥S => e.1 * QuotientGroup.mk' A e.2.1 = u), x e) +
      (if u = q₀ then 1 else 0)

theorem isBalanced_walkCounts {G : Type} [Group G] (A : Subgroup G) [A.Normal] [Fintype (G ⧸ A)]
    [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G} (q₀ : G ⧸ A) (l : List ↥S) :
    isBalanced A q₀ (walkEnd A q₀ l) (walkCounts A q₀ l) := by
  induction l generalizing q₀ with
  | nil =>
    intro u
    rw [walkEnd_nil]
    simp [walkCounts]
  | cons s₀ tl ih =>
    intro u
    have htl := ih (q₀ * QuotientGroup.mk' A s₀.1) u
    rw [walkEnd_cons]
    simp only [walkCounts, Pi.add_apply, Finset.sum_add_distrib]
    have hout : ∑ s : ↥S, (Pi.single (q₀, s₀) 1 : (G ⧸ A) × ↥S → ℕ) (u, s) =
        if u = q₀ then 1 else 0 := by
      by_cases hu : u = q₀
      · subst hu
        rw [if_pos rfl, Finset.sum_eq_single s₀]
        · simp
        · intro s _ hs; exact Pi.single_eq_of_ne (fun h => hs (Prod.mk.inj h).2) 1
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hu]
        apply Finset.sum_eq_zero
        intro s _
        exact Pi.single_eq_of_ne (fun h => hu (Prod.mk.inj h).1) 1
    have hin : ∑ e ∈ Finset.univ.filter
          (fun e : (G ⧸ A) × ↥S => e.1 * QuotientGroup.mk' A e.2.1 = u),
          (Pi.single (q₀, s₀) 1 : (G ⧸ A) × ↥S → ℕ) e =
        if u = q₀ * QuotientGroup.mk' A s₀.1 then 1 else 0 := by
      by_cases hu : u = q₀ * QuotientGroup.mk' A s₀.1
      · subst hu
        rw [if_pos rfl, Finset.sum_eq_single (q₀, s₀)]
        · simp
        · intro e _ he; exact Pi.single_eq_of_ne he 1
        · intro hmem
          exfalso; apply hmem
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, rfl⟩
      · rw [if_neg hu]
        apply Finset.sum_eq_zero
        intro e he
        rw [Finset.mem_filter] at he
        exact Pi.single_eq_of_ne (fun h => hu (h ▸ he.2).symm) 1
    rw [hout, hin]
    omega

theorem reachable_end_of_balanced {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [Fintype (G ⧸ A)] [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G}
    {q₀ q₁ : G ⧸ A} {z : (G ⧸ A) × ↥S → ℕ} (hbal : isBalanced A q₀ q₁ z) :
    ∃ p : List ↥S, walkEnd A q₀ p = q₁ ∧ ∀ e, walkCounts A q₀ p e ≤ z e := by
  classical
  let R : Set (G ⧸ A) :=
    {u | ∃ p : List ↥S, walkEnd A q₀ p = u ∧ ∀ e, walkCounts A q₀ p e ≠ 0 → z e ≠ 0}
  have hq₁_mem : q₁ ∈ R := by
    by_contra hq₁_not
    let RF : Finset (G ⧸ A) := Finset.univ.filter (· ∈ R)
    have hq₀_RF : q₀ ∈ RF := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, [], rfl, fun e he => by simp [walkCounts] at he⟩
    have hq₁_RF : q₁ ∉ RF := by
      rw [Finset.mem_filter]; rintro ⟨-, h⟩; exact hq₁_not h
    have hsum := Finset.sum_congr (s₁ := RF) (s₂ := RF) rfl (fun u _ => hbal u)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hite₁ : ∑ u ∈ RF, (if u = q₁ then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      split_ifs with h
      · subst h; exact absurd hu hq₁_RF
      · rfl
    have hite₀ : ∑ u ∈ RF, (if u = q₀ then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single q₀]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd hq₀_RF h
    rw [hite₁, hite₀] at hsum
    have hout_eq : ∑ u ∈ RF, ∑ s : ↥S, z (u, s) =
        ∑ e : (G ⧸ A) × ↥S, if e.1 ∈ RF then z e else 0 := by
      rw [Fintype.sum_prod_type]
      trans ∑ u : G ⧸ A, if u ∈ RF then ∑ s : ↥S, z (u, s) else 0
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext u; simp) (fun _ _ => rfl)
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ RF <;> simp [hu]
    have hin_eq : ∑ u ∈ RF, ∑ e ∈ Finset.univ.filter
          (fun e : (G ⧸ A) × ↥S => e.1 * QuotientGroup.mk' A e.2.1 = u), z e =
        ∑ e : (G ⧸ A) × ↥S, if e.1 * QuotientGroup.mk' A e.2.1 ∈ RF then z e else 0 := by
      trans ∑ e : (G ⧸ A) × ↥S, ∑ u ∈ RF,
        if e.1 * QuotientGroup.mk' A e.2.1 = u then z e else 0
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
      · refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hmem : e.1 * QuotientGroup.mk' A e.2.1 ∈ RF
        · rw [if_pos hmem, Finset.sum_eq_single (e.1 * QuotientGroup.mk' A e.2.1)]
          · simp
          · intro u _ hu; exact if_neg hu.symm
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          apply Finset.sum_eq_zero
          intro u hu
          rw [if_neg]
          intro heq
          rw [heq] at hmem
          exact hmem hu
    rw [hout_eq, hin_eq] at hsum
    have hle : (∑ e : (G ⧸ A) × ↥S, if e.1 ∈ RF then z e else 0) ≤
        ∑ e : (G ⧸ A) × ↥S, if e.1 * QuotientGroup.mk' A e.2.1 ∈ RF then z e else 0 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases hz : z e = 0
      · simp [hz]
      · split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          rw [Finset.mem_filter] at h1 ⊢
          obtain ⟨p₀, hp₀_end, hp₀_cnt⟩ := h1.2
          refine ⟨Finset.mem_univ _, p₀ ++ [e.2], ?_, ?_⟩
          · rw [walkEnd_append, hp₀_end]; rfl
          · intro e' he'
            rw [walkCounts_append, hp₀_end, Pi.add_apply] at he'
            simp only [walkCounts, Pi.add_apply, Pi.zero_apply, add_zero] at he'
            by_cases h_eq : e' = e
            · rwa [h_eq]
            · have hs0 : (Pi.single (e.1, e.2) 1 : (G ⧸ A) × ↥S → ℕ) e' = 0 :=
                Pi.single_eq_of_ne (by simpa [Prod.mk.eta] using h_eq) 1
              rw [hs0, add_zero] at he'
              exact hp₀_cnt e' he'
        · exact Nat.zero_le _
        · exact le_rfl
    omega
  obtain ⟨p₀, hp₀_end, hp₀_cnt⟩ := hq₁_mem
  obtain ⟨p, -, hp_end, hp_le, hp_nodup⟩ := exists_simple_walk A p₀.length q₀ p₀ le_rfl
  refine ⟨p, hp_end.trans hp₀_end, fun e => ?_⟩
  by_cases h0 : walkCounts A q₀ p e = 0
  · omega
  · have hze : z e ≠ 0 := hp₀_cnt e (by have := hp_le e; omega)
    have h1 : walkCounts A q₀ p e ≤ 1 := by
      have hc := walkCounts_le_count_walkSrcs A q₀ p e
      rw [List.Nodup.count hp_nodup] at hc
      split_ifs at hc <;> omega
    omega

def visVerts {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G} :
    G ⧸ A → List ↥S → List (G ⧸ A)
  | q, [] => [q]
  | q, s :: tl => q :: visVerts A (q * QuotientGroup.mk' A s.1) tl

theorem head_mem_visVerts {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G}
    (q : G ⧸ A) (l : List ↥S) : q ∈ visVerts A q l := by
  cases l <;> simp [visVerts]

theorem mem_visVerts_split {G : Type} [Group G] (A : Subgroup G) [A.Normal] {S : Finset G}
    (q v : G ⧸ A) (l : List ↥S) (hv : v ∈ visVerts A q l) :
    ∃ l₁ l₂ : List ↥S, l = l₁ ++ l₂ ∧ walkEnd A q l₁ = v := by
  induction l generalizing q with
  | nil =>
    simp only [visVerts, List.mem_singleton] at hv
    subst hv
    exact ⟨[], [], rfl, rfl⟩
  | cons s tl ih =>
    simp only [visVerts, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨[], s :: tl, rfl, rfl⟩
    · obtain ⟨l₁, l₂, rfl, hend⟩ := ih (q * QuotientGroup.mk' A s.1) hv
      exact ⟨s :: l₁, l₂, rfl, hend⟩

theorem tgt_mem_visVerts_of_walkCounts {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G} (q : G ⧸ A) (w : List ↥S)
    (e : (G ⧸ A) × ↥S) (he : walkCounts A q w e ≠ 0) :
    e.1 * QuotientGroup.mk' A e.2.1 ∈ visVerts A q w := by
  induction w generalizing q with
  | nil => simp [walkCounts] at he
  | cons s tl ih =>
    simp only [walkCounts, Pi.add_apply] at he
    simp only [visVerts, List.mem_cons]
    by_cases h_eq : e = (q, s)
    · subst h_eq
      exact Or.inr (head_mem_visVerts A _ tl)
    · have hs0 : (Pi.single (q, s) 1 : (G ⧸ A) × ↥S → ℕ) e = 0 :=
        Pi.single_eq_of_ne h_eq 1
      rw [hs0, zero_add] at he
      exact Or.inr (ih _ he)

theorem exists_walk_of_balanced_reachable {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [Fintype (G ⧸ A)] [DecidableEq (G ⧸ A)] [DecidableEq G] {S : Finset G}
    (q₀ q₁ : G ⧸ A) (x : (G ⧸ A) × ↥S → ℕ) (hbal : isBalanced A q₀ q₁ x)
    (hreach : ∀ e, x e ≠ 0 →
      ∃ p : List ↥S, walkEnd A q₀ p = e.1 ∧ ∀ e', walkCounts A q₀ p e' ≠ 0 → x e' ≠ 0) :
    ∃ l : List ↥S, walkEnd A q₀ l = q₁ ∧ walkCounts A q₀ l = x := by
  obtain ⟨w₀, hw₀_end, hw₀_le⟩ := reachable_end_of_balanced A hbal
  let y₀ : (G ⧸ A) × ↥S → ℕ := fun e => x e - walkCounts A q₀ w₀ e
  have hy₀_add : walkCounts A q₀ w₀ + y₀ = x := by
    ext e; simp only [Pi.add_apply, y₀]; have := hw₀_le e; omega
  have hw₀_bal := isBalanced_walkCounts A q₀ w₀
  rw [hw₀_end] at hw₀_bal
  have hy₀_bal : isBalanced A q₁ q₁ y₀ := by
    intro u
    have h1 := hbal u
    have h2 := hw₀_bal u
    rw [← hy₀_add] at h1
    simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
    omega
  suffices hmain : ∀ (N : ℕ) (w : List ↥S) (y : (G ⧸ A) × ↥S → ℕ),
      ∑ e, y e ≤ N → walkEnd A q₀ w = q₁ → walkCounts A q₀ w + y = x →
        isBalanced A q₁ q₁ y → ∃ l : List ↥S, walkEnd A q₀ l = q₁ ∧ walkCounts A q₀ l = x by
    exact hmain (∑ e, y₀ e) w₀ y₀ le_rfl hw₀_end hy₀_add hy₀_bal
  intro N
  induction N with
  | zero =>
    intro w y hN hw_end hwy _
    have hy0 : y = 0 := by
      ext e
      exact Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hN) e (Finset.mem_univ e)
    rw [hy0, add_zero] at hwy
    exact ⟨w, hw_end, hwy⟩
  | succ N ih =>
    intro w y hN hw_end hwy hy_bal
    by_cases hsum0 : ∑ e, y e = 0
    · have hy0 : y = 0 := by
        ext e
        exact Finset.sum_eq_zero_iff.mp hsum0 e (Finset.mem_univ e)
      rw [hy0, add_zero] at hwy
      exact ⟨w, hw_end, hwy⟩
    · obtain ⟨e_star, _, he_star⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
      have hex_vis : ∃ e : (G ⧸ A) × ↥S, e.1 ∈ visVerts A q₀ w ∧ y e ≠ 0 := by
        by_contra hno
        push Not at hno
        have hx_star : x e_star ≠ 0 := by
          rw [← hwy]; simp only [Pi.add_apply]; omega
        obtain ⟨p, hp_end, hp_cnt⟩ := hreach e_star hx_star
        have hp_stay : ∀ (u : G ⧸ A) (p' : List ↥S),
            u ∈ visVerts A q₀ w → (∀ e', walkCounts A u p' e' ≠ 0 → x e' ≠ 0) →
              walkEnd A u p' ∈ visVerts A q₀ w := by
          intro u p'
          induction p' generalizing u with
          | nil => intro hu _; exact hu
          | cons s tl ih_p =>
            intro hu hcnt_p
            apply ih_p (u * QuotientGroup.mk' A s.1)
            · have hx_us : x (u, s) ≠ 0 := by
                apply hcnt_p (u, s)
                simp [walkCounts]
              have hy_us : y (u, s) = 0 := hno (u, s) hu
              have hw_us : walkCounts A q₀ w (u, s) ≠ 0 := by
                have h_eq := congrFun hwy (u, s)
                simp only [Pi.add_apply] at h_eq
                omega
              exact tgt_mem_visVerts_of_walkCounts A q₀ w (u, s) hw_us
            · intro e' he'
              apply hcnt_p e'
              simp only [walkCounts, Pi.add_apply]
              omega
        have h_in : e_star.1 ∈ visVerts A q₀ w := by
          rw [← hp_end]
          exact hp_stay q₀ p (head_mem_visVerts A q₀ w) hp_cnt
        exact he_star (hno e_star h_in)
      obtain ⟨⟨v, s₀⟩, hv_vis, hys₀⟩ := hex_vis
      let y' : (G ⧸ A) × ↥S → ℕ := fun e => y e - (Pi.single (v, s₀) 1 : (G ⧸ A) × ↥S → ℕ) e
      have hy'_add : (Pi.single (v, s₀) 1 : (G ⧸ A) × ↥S → ℕ) + y' = y := by
        ext e
        simp only [Pi.add_apply, y']
        by_cases he : e = (v, s₀)
        · subst he; rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne he 1]; omega
      have hy'_bal : isBalanced A (v * QuotientGroup.mk' A s₀.1) v y' := by
        intro u
        have h1 := hy_bal u
        have h2 := isBalanced_walkCounts A v [s₀] u
        rw [walkEnd_cons, walkEnd_nil] at h2
        rw [← hy'_add] at h1
        simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
        simp only [walkCounts, Pi.add_apply, Pi.zero_apply, add_zero] at h2
        omega
      obtain ⟨p', hp'_end, hp'_le⟩ := reachable_end_of_balanced A hy'_bal
      let cyc : List ↥S := s₀ :: p'
      have hcyc_end : walkEnd A v cyc = v := hp'_end
      have hcyc_le : ∀ e, walkCounts A v cyc e ≤ y e := by
        intro e
        rw [← hy'_add]
        simp only [cyc, walkCounts, Pi.add_apply]
        exact Nat.add_le_add_left (hp'_le e) _
      obtain ⟨w₁, w₂, rfl, hw₁_end⟩ := mem_visVerts_split A q₀ v w hv_vis
      let w_new : List ↥S := w₁ ++ cyc ++ w₂
      let y_new : (G ⧸ A) × ↥S → ℕ := fun e => y e - walkCounts A v cyc e
      have hw_new_end : walkEnd A q₀ w_new = q₁ := by
        simp only [w_new, List.append_assoc, walkEnd_append, hw₁_end, hcyc_end]
        rw [walkEnd_append, hw₁_end] at hw_end
        exact hw_end
      have hw_new_cnt : walkCounts A q₀ w_new = walkCounts A q₀ (w₁ ++ w₂) + walkCounts A v cyc := by
        ext e
        simp only [w_new, List.append_assoc, walkCounts_append, hw₁_end, hcyc_end, Pi.add_apply]
        omega
      have hwy_new : walkCounts A q₀ w_new + y_new = x := by
        ext e
        have h_old := congrFun hwy e
        have h_cnt := congrFun hw_new_cnt e
        have h_le := hcyc_le e
        simp only [Pi.add_apply, y_new] at h_old h_cnt ⊢
        omega
      have hy_new_bal : isBalanced A q₁ q₁ y_new := by
        intro u
        have h1 := hy_bal u
        have h2 := isBalanced_walkCounts A v cyc u
        rw [hcyc_end] at h2
        have h3 : y_new + walkCounts A v cyc = y := by
          ext e; simp only [Pi.add_apply, y_new]; have := hcyc_le e; omega
        rw [← h3] at h1
        simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
        omega
      have hy_new_sum : ∑ e, y_new e ≤ N := by
        have hsum_split : ∑ e, y_new e + ∑ e, walkCounts A v cyc e = ∑ e, y e := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [y_new]; have := hcyc_le e; omega
        have hcyc_pos : 0 < ∑ e, walkCounts A v cyc e := by
          rw [sum_walkCounts]; simp [cyc]
        omega
      exact ih w_new y_new hy_new_sum hw_new_end hwy_new hy_new_bal

end EvettsWalks

namespace EvettsPoly

abbrev AffForm (k : ℕ) := (Fin k → ℤ) × ℤ

def evalAff {k : ℕ} (f : AffForm k) (x : Fin k → ℤ) : ℤ :=
  (∑ i : Fin k, f.1 i * x i) + f.2

def affConst (k : ℕ) (c : ℤ) : AffForm k := (0, c)

def affVar {k : ℕ} (i : Fin k) : AffForm k := (Pi.single i 1, 0)

def affAdd {k : ℕ} (f g : AffForm k) : AffForm k := (f.1 + g.1, f.2 + g.2)

def affSub {k : ℕ} (f g : AffForm k) : AffForm k := (f.1 - g.1, f.2 - g.2)

def affScale {k : ℕ} (q : ℤ) (f : AffForm k) : AffForm k := (q • f.1, q * f.2)

theorem evalAff_const {k : ℕ} (c : ℤ) (x : Fin k → ℤ) :
    evalAff (affConst k c) x = c := by
  simp [evalAff, affConst]

theorem evalAff_var {k : ℕ} (i : Fin k) (x : Fin k → ℤ) :
    evalAff (affVar i) x = x i := by
  simp only [evalAff, affVar, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem evalAff_add {k : ℕ} (f g : AffForm k) (x : Fin k → ℤ) :
    evalAff (affAdd f g) x = evalAff f x + evalAff g x := by
  simp only [evalAff, affAdd, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem evalAff_sub {k : ℕ} (f g : AffForm k) (x : Fin k → ℤ) :
    evalAff (affSub f g) x = evalAff f x - evalAff g x := by
  simp only [evalAff, affSub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem evalAff_scale {k : ℕ} (q : ℤ) (f : AffForm k) (x : Fin k → ℤ) :
    evalAff (affScale q f) x = q * evalAff f x := by
  simp only [evalAff, affScale, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

def compAff {k m : ℕ} (f : AffForm m) (g : Fin m → AffForm k) : AffForm k :=
  (fun i => ∑ j : Fin m, f.1 j * (g j).1 i, (∑ j : Fin m, f.1 j * (g j).2) + f.2)

theorem evalAff_comp {k m : ℕ} (f : AffForm m) (g : Fin m → AffForm k) (x : Fin k → ℤ) :
    evalAff (compAff f g) x = evalAff f (fun j => evalAff (g j) x) := by
  simp only [evalAff, compAff, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∑ i : Fin k, ∑ j : Fin m, f.1 j * (g j).1 i * x i =
      ∑ j : Fin m, ∑ i : Fin k, f.1 j * ((g j).1 i * x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hswap]
  ring

theorem evalAff_snoc {k : ℕ} (f : AffForm (k + 1)) (y : Fin k → ℤ) (z : ℤ) :
    evalAff f (Fin.snoc (α := fun _ => ℤ) y z) =
      f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y := by
  simp only [evalAff, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
  ring

structure BasicPoly (k : ℕ) where
  ineqs : List (AffForm k)
  congs : List (ℕ × AffForm k)

def BasicPoly.toSet {k : ℕ} (B : BasicPoly k) : Set (Fin k → ℤ) :=
  {x | (∀ f ∈ B.ineqs, 0 ≤ evalAff f x) ∧
       (∀ c ∈ B.congs, ((c.1 + 1 : ℕ) : ℤ) ∣ evalAff c.2 x)}

def BasicPoly.univ (k : ℕ) : BasicPoly k := ⟨[], []⟩

@[simp]
theorem BasicPoly.toSet_univ (k : ℕ) : (BasicPoly.univ k).toSet = Set.univ := by
  ext x
  simp [BasicPoly.univ, BasicPoly.toSet]

def BasicPoly.inter {k : ℕ} (B₁ B₂ : BasicPoly k) : BasicPoly k :=
  ⟨B₁.ineqs ++ B₂.ineqs, B₁.congs ++ B₂.congs⟩

@[simp]
theorem BasicPoly.toSet_inter {k : ℕ} (B₁ B₂ : BasicPoly k) :
    (B₁.inter B₂).toSet = B₁.toSet ∩ B₂.toSet := by
  ext x
  simp only [BasicPoly.inter, BasicPoly.toSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
    List.mem_append]
  constructor
  · rintro ⟨hi, hc⟩
    exact ⟨⟨fun f hf => hi f (Or.inl hf), fun c hc1 => hc c (Or.inl hc1)⟩,
      ⟨fun f hf => hi f (Or.inr hf), fun c hc2 => hc c (Or.inr hc2)⟩⟩
  · rintro ⟨⟨hi1, hc1⟩, ⟨hi2, hc2⟩⟩
    exact ⟨fun f hf => hf.elim (hi1 f) (hi2 f), fun c hc => hc.elim (hc1 c) (hc2 c)⟩

def BasicPoly.pullback {k m : ℕ} (g : Fin m → AffForm k) (B : BasicPoly m) : BasicPoly k :=
  ⟨B.ineqs.map (fun f => compAff f g), B.congs.map (fun c => (c.1, compAff c.2 g))⟩

theorem BasicPoly.mem_toSet_pullback {k m : ℕ} (g : Fin m → AffForm k) (B : BasicPoly m)
    (x : Fin k → ℤ) :
    x ∈ (B.pullback g).toSet ↔ (fun j => evalAff (g j) x) ∈ B.toSet := by
  simp only [BasicPoly.pullback, BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨hi, hc⟩
    refine ⟨fun f hf => ?_, fun c hcm => ?_⟩
    · have h := hi (compAff f g) ⟨f, hf, rfl⟩
      rwa [evalAff_comp] at h
    · have h := hc (c.1, compAff c.2 g) ⟨c, hcm, rfl⟩
      rwa [evalAff_comp] at h
  · rintro ⟨hi, hc⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      rw [evalAff_comp]
      exact hi f hf
    · rintro _ ⟨c, hcm, rfl⟩
      dsimp only
      rw [evalAff_comp]
      exact hc c hcm

def polyUnion {k : ℕ} (L : List (BasicPoly k)) : Set (Fin k → ℤ) :=
  {x | ∃ B ∈ L, x ∈ B.toSet}

@[simp]
theorem polyUnion_nil {k : ℕ} : polyUnion ([] : List (BasicPoly k)) = ∅ := by
  ext x; simp [polyUnion]

@[simp]
theorem polyUnion_cons {k : ℕ} (B : BasicPoly k) (L : List (BasicPoly k)) :
    polyUnion (B :: L) = B.toSet ∪ polyUnion L := by
  ext x; simp [polyUnion, or_and_right, exists_or]

@[simp]
theorem polyUnion_append {k : ℕ} (L₁ L₂ : List (BasicPoly k)) :
    polyUnion (L₁ ++ L₂) = polyUnion L₁ ∪ polyUnion L₂ := by
  ext x; simp [polyUnion, List.mem_append, or_and_right, exists_or]

def IsPoly {k : ℕ} (S : Set (Fin k → ℤ)) : Prop :=
  ∃ L : List (BasicPoly k), S = polyUnion L

def IsDisjPoly {k : ℕ} (S : Set (Fin k → ℤ)) : Prop :=
  ∃ L : List (BasicPoly k),
    L.Pairwise (fun B₁ B₂ => Disjoint B₁.toSet B₂.toSet) ∧ S = polyUnion L

theorem isPoly_empty (k : ℕ) : IsPoly (∅ : Set (Fin k → ℤ)) :=
  ⟨[], polyUnion_nil.symm⟩

theorem isPoly_univ (k : ℕ) : IsPoly (Set.univ : Set (Fin k → ℤ)) :=
  ⟨[BasicPoly.univ k], by simp⟩

theorem isPoly_basic {k : ℕ} (B : BasicPoly k) : IsPoly B.toSet :=
  ⟨[B], by simp⟩

theorem isPoly_union {k : ℕ} {S₁ S₂ : Set (Fin k → ℤ)} (h₁ : IsPoly S₁) (h₂ : IsPoly S₂) :
    IsPoly (S₁ ∪ S₂) := by
  obtain ⟨L₁, rfl⟩ := h₁
  obtain ⟨L₂, rfl⟩ := h₂
  exact ⟨L₁ ++ L₂, (polyUnion_append L₁ L₂).symm⟩

def interPolyList {k : ℕ} (L₁ L₂ : List (BasicPoly k)) : List (BasicPoly k) :=
  L₁.flatMap (fun B₁ => L₂.map (fun B₂ => B₁.inter B₂))

theorem polyUnion_interPolyList {k : ℕ} (L₁ L₂ : List (BasicPoly k)) :
    polyUnion (interPolyList L₁ L₂) = polyUnion L₁ ∩ polyUnion L₂ := by
  ext x
  simp only [polyUnion, interPolyList, Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_flatMap,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨B₁, h₁, B₂, h₂, rfl⟩, hx⟩
    rw [BasicPoly.toSet_inter] at hx
    exact ⟨⟨B₁, h₁, hx.1⟩, ⟨B₂, h₂, hx.2⟩⟩
  · rintro ⟨⟨B₁, h₁, hx₁⟩, ⟨B₂, h₂, hx₂⟩⟩
    refine ⟨B₁.inter B₂, ⟨B₁, h₁, B₂, h₂, rfl⟩, ?_⟩
    rw [BasicPoly.toSet_inter]
    exact ⟨hx₁, hx₂⟩

theorem pairwise_interPolyList {k : ℕ} {L₁ L₂ : List (BasicPoly k)}
    (hd₁ : L₁.Pairwise (fun A B => Disjoint A.toSet B.toSet))
    (hd₂ : L₂.Pairwise (fun A B => Disjoint A.toSet B.toSet)) :
    (interPolyList L₁ L₂).Pairwise (fun A B => Disjoint A.toSet B.toSet) := by
  induction L₁ with
  | nil => simp [interPolyList]
  | cons B₁ rest ih =>
    rw [List.pairwise_cons] at hd₁
    simp only [interPolyList, List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hd₁.2, ?_⟩
    · rw [List.pairwise_map]
      refine hd₂.imp fun {A B} h => ?_
      rw [BasicPoly.toSet_inter, BasicPoly.toSet_inter]
      exact h.mono inf_le_right inf_le_right
    · intro A hA C hC
      rw [List.mem_map] at hA
      obtain ⟨B₂, _, rfl⟩ := hA
      rw [List.mem_flatMap] at hC
      obtain ⟨B₁', hB₁', hC'⟩ := hC
      rw [List.mem_map] at hC'
      obtain ⟨B₂', _, rfl⟩ := hC'
      rw [BasicPoly.toSet_inter, BasicPoly.toSet_inter]
      exact (hd₁.1 B₁' hB₁').mono inf_le_left inf_le_left

theorem isPoly_inter {k : ℕ} {S₁ S₂ : Set (Fin k → ℤ)} (h₁ : IsPoly S₁) (h₂ : IsPoly S₂) :
    IsPoly (S₁ ∩ S₂) := by
  obtain ⟨L₁, rfl⟩ := h₁
  obtain ⟨L₂, rfl⟩ := h₂
  exact ⟨interPolyList L₁ L₂, (polyUnion_interPolyList L₁ L₂).symm⟩

theorem isPoly_preimage_aff {k m : ℕ} (g : Fin m → AffForm k) {S : Set (Fin m → ℤ)}
    (hS : IsPoly S) : IsPoly {x | (fun j => evalAff (g j) x) ∈ S} := by
  obtain ⟨L, rfl⟩ := hS
  refine ⟨L.map (BasicPoly.pullback g), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, polyUnion, List.mem_map]
  constructor
  · rintro ⟨B, hB, hx⟩
    exact ⟨B.pullback g, ⟨B, hB, rfl⟩, (BasicPoly.mem_toSet_pullback g B x).mpr hx⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
    exact ⟨B, hB, (BasicPoly.mem_toSet_pullback g B x).mp hx⟩

theorem isPoly_biUnion {ι : Type*} {k : ℕ} (s : Finset ι) (F : ι → Set (Fin k → ℤ))
    (hF : ∀ i ∈ s, IsPoly (F i)) : IsPoly (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_empty k
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isPoly_union (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem isPoly_biInter {ι : Type*} {k : ℕ} (s : Finset ι) (F : ι → Set (Fin k → ℤ))
    (hF : ∀ i ∈ s, IsPoly (F i)) : IsPoly (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_univ k
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact isPoly_inter (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

-- Disjoint complement of atoms and BasicPoly
def complIneq {k : ℕ} (f : AffForm k) : List (BasicPoly k) :=
  [⟨[affSub (affConst k (-1)) f], []⟩]

theorem polyUnion_complIneq {k : ℕ} (f : AffForm k) :
    polyUnion (complIneq f) = (BasicPoly.toSet ⟨[f], []⟩)ᶜ := by
  ext x
  simp only [complIneq, polyUnion_cons, polyUnion_nil, Set.union_empty, BasicPoly.toSet,
    Set.mem_compl_iff, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
    List.not_mem_nil, IsEmpty.forall_iff, imp_true_iff, and_true]
  rw [evalAff_sub, evalAff_const]
  omega

theorem pairwise_complIneq {k : ℕ} (f : AffForm k) :
    (complIneq f).Pairwise (fun A B => Disjoint A.toSet B.toSet) := by
  simp [complIneq]

def complCongAtom {k : ℕ} (d : ℕ) (f : AffForm k) (r : ℕ) : BasicPoly k :=
  ⟨[], [(d, affSub f (affConst k ((r : ℤ) + 1)))]⟩

def complCong {k : ℕ} (c : ℕ × AffForm k) : List (BasicPoly k) :=
  (List.range c.1).map (complCongAtom c.1 c.2)

theorem dvd_sub_emod (a m : ℤ) : m ∣ a - a % m := by
  refine ⟨a / m, ?_⟩
  have h := Int.emod_add_mul_ediv a m
  linarith

theorem polyUnion_complCong {k : ℕ} (c : ℕ × AffForm k) :
    polyUnion (complCong c) = (BasicPoly.toSet ⟨[], [c]⟩)ᶜ := by
  ext x
  simp only [complCong, polyUnion, List.mem_map, List.mem_range, BasicPoly.toSet,
    Set.mem_compl_iff, Set.mem_ofPred_eq, List.not_mem_nil, IsEmpty.forall_iff, imp_true_iff,
    true_and, List.mem_singleton, forall_eq]
  set m : ℤ := ((c.1 + 1 : ℕ) : ℤ)
  have hm : 0 < m := by positivity
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hx⟩ hc
    have hdvd := hx.2 (c.1, affSub c.2 (affConst k ((r : ℤ) + 1))) (by simp [complCongAtom])
    dsimp only at hdvd
    rw [evalAff_sub, evalAff_const] at hdvd
    have hsub : m ∣ ((r : ℤ) + 1) := by
      have h1 := dvd_sub hc hdvd
      have h2 : evalAff c.2 x - (evalAff c.2 x - ((r : ℤ) + 1)) = (r : ℤ) + 1 := by ring
      rwa [h2] at h1
    have hle := Int.le_of_dvd (by omega) hsub
    have hm_eq : m = (c.1 : ℤ) + 1 := by simp [m]
    omega
  · intro hndvd
    let rem : ℤ := evalAff c.2 x % m
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
    have hrem1 : rem < m := Int.emod_lt_of_pos _ hm
    have hrem_ne : rem ≠ 0 := by
      intro h0
      exact hndvd (Int.dvd_of_emod_eq_zero h0)
    have hm_eq : m = (c.1 : ℤ) + 1 := by simp [m]
    let r : ℕ := (rem - 1).toNat
    have hr_lt : r < c.1 := by omega
    have hr_eq : (r : ℤ) + 1 = rem := by omega
    refine ⟨complCongAtom c.1 c.2 r, ⟨r, hr_lt, rfl⟩, fun f hf => by simp [complCongAtom] at hf, ?_⟩
    intro c' hc'
    simp only [complCongAtom, List.mem_singleton] at hc'
    subst hc'
    dsimp only
    rw [evalAff_sub, evalAff_const, hr_eq]
    exact dvd_sub_emod (evalAff c.2 x) m

theorem pairwise_complCong {k : ℕ} (c : ℕ × AffForm k) :
    (complCong c).Pairwise (fun A B => Disjoint A.toSet B.toSet) := by
  unfold complCong
  rw [List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne => ?_
  rw [List.mem_range] at hr₁ hr₂
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [complCongAtom, BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
    evalAff_sub, evalAff_const] at hx₁ hx₂
  have hsub := dvd_sub hx₁.2 hx₂.2
  have heq : (evalAff c.2 x - ((r₁ : ℤ) + 1)) - (evalAff c.2 x - ((r₂ : ℤ) + 1)) =
      (r₂ : ℤ) - (r₁ : ℤ) := by ring
  rw [heq] at hsub
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hle := Int.le_of_dvd (by omega) hsub
    omega
  · exact hne rfl
  · have hle := Int.le_of_dvd (by omega) (dvd_neg.mpr hsub)
    omega

def complAtomChain {k : ℕ} : List (BasicPoly k × List (BasicPoly k)) → List (BasicPoly k)
  | [] => []
  | (A, Ac) :: rest => Ac ++ (complAtomChain rest).map (fun B => A.inter B)

theorem complAtomChain_spec {k : ℕ} (atoms : List (BasicPoly k × List (BasicPoly k)))
    (hspec : ∀ p ∈ atoms,
      p.2.Pairwise (fun A B => Disjoint A.toSet B.toSet) ∧ polyUnion p.2 = p.1.toSetᶜ) :
    (complAtomChain atoms).Pairwise (fun A B => Disjoint A.toSet B.toSet) ∧
      polyUnion (complAtomChain atoms) = (⋂ p ∈ atoms, p.1.toSet)ᶜ := by
  induction atoms with
  | nil => simp [complAtomChain]
  | cons hd tl ih =>
    have hhd := hspec hd (by simp)
    have htl := ih (fun p hp => hspec p (List.mem_cons_of_mem _ hp))
    simp only [complAtomChain, polyUnion_append, List.pairwise_append]
    have hmap_union : polyUnion (List.map (fun B => hd.1.inter B) (complAtomChain tl)) =
        hd.1.toSet ∩ polyUnion (complAtomChain tl) := by
      ext x
      simp only [polyUnion, List.mem_map, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
        rw [BasicPoly.toSet_inter] at hx
        exact ⟨hx.1, B, hB, hx.2⟩
      · rintro ⟨hx₁, B, hB, hx₂⟩
        refine ⟨hd.1.inter B, ⟨B, hB, rfl⟩, ?_⟩
        rw [BasicPoly.toSet_inter]
        exact ⟨hx₁, hx₂⟩
    refine ⟨⟨hhd.1, ?_, ?_⟩, ?_⟩
    · rw [List.pairwise_map]
      refine htl.1.imp fun {A B} h => ?_
      rw [BasicPoly.toSet_inter, BasicPoly.toSet_inter]
      exact h.mono inf_le_right inf_le_right
    · intro A hA C hC
      rw [List.mem_map] at hC
      obtain ⟨B, _, rfl⟩ := hC
      rw [BasicPoly.toSet_inter]
      have hA_sub : A.toSet ⊆ hd.1.toSetᶜ := by
        rw [← hhd.2]
        intro x hx
        exact ⟨A, hA, hx⟩
      rw [Set.disjoint_left]
      intro x hxA hxC
      exact hA_sub hxA hxC.1
    · rw [hmap_union, hhd.2, htl.2]
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        List.mem_cons, forall_eq_or_imp]
      tauto

def complBasic {k : ℕ} (B : BasicPoly k) : List (BasicPoly k) :=
  complAtomChain
    ((B.ineqs.map fun f => (⟨[f], []⟩, complIneq f)) ++
     (B.congs.map fun c => (⟨[], [c]⟩, complCong c)))

theorem complBasic_spec {k : ℕ} (B : BasicPoly k) :
    (complBasic B).Pairwise (fun A C => Disjoint A.toSet C.toSet) ∧
      polyUnion (complBasic B) = B.toSetᶜ := by
  unfold complBasic
  have h := complAtomChain_spec
    ((B.ineqs.map fun f => (⟨[f], []⟩, complIneq f)) ++
     (B.congs.map fun c => (⟨[], [c]⟩, complCong c))) ?_
  · refine ⟨h.1, ?_⟩
    rw [h.2]
    congr 1
    ext x
    rw [Set.mem_iInter₂]
    constructor
    · intro hall
      refine ⟨fun f hf => ?_, fun c hc => ?_⟩
      · have hmem : ((⟨[f], []⟩ : BasicPoly k), complIneq f) ∈
            (B.ineqs.map fun g => (⟨[g], []⟩, complIneq g)) ++
            (B.congs.map fun d => (⟨[], [d]⟩, complCong d)) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
        exact (hall _ hmem).1 f (by simp)
      · have hmem : ((⟨[], [c]⟩ : BasicPoly k), complCong c) ∈
            (B.ineqs.map fun g => (⟨[g], []⟩, complIneq g)) ++
            (B.congs.map fun d => (⟨[], [d]⟩, complCong d)) :=
          List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        exact (hall _ hmem).2 c (by simp)
    · rintro ⟨hi, hc⟩ p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨f, hf, hpeq⟩ := List.mem_map.mp hp
        rw [← hpeq]
        refine ⟨fun g hg => ?_, fun c' hc' => by simp at hc'⟩
        rw [List.mem_singleton] at hg; rw [hg]; exact hi f hf
      · obtain ⟨c, hcm, hpeq⟩ := List.mem_map.mp hp
        rw [← hpeq]
        refine ⟨fun g hg => by simp at hg, fun c' hc' => ?_⟩
        rw [List.mem_singleton] at hc'; rw [hc']; exact hc c hcm
  · intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨f, _, rfl⟩ | ⟨c, _, rfl⟩
    · exact ⟨pairwise_complIneq f, polyUnion_complIneq f⟩
    · exact ⟨pairwise_complCong c, polyUnion_complCong c⟩

def complPolyList {k : ℕ} : List (BasicPoly k) → List (BasicPoly k)
  | [] => [BasicPoly.univ k]
  | B :: L => interPolyList (complBasic B) (complPolyList L)

theorem complPolyList_spec {k : ℕ} (L : List (BasicPoly k)) :
    (complPolyList L).Pairwise (fun A C => Disjoint A.toSet C.toSet) ∧
      polyUnion (complPolyList L) = (polyUnion L)ᶜ := by
  induction L with
  | nil => simp [complPolyList]
  | cons B L ih =>
    simp only [complPolyList]
    have hB := complBasic_spec B
    refine ⟨pairwise_interPolyList hB.1 ih.1, ?_⟩
    rw [polyUnion_interPolyList, hB.2, ih.2, polyUnion_cons, Set.compl_union]

theorem isPoly_compl {k : ℕ} {S : Set (Fin k → ℤ)} (hS : IsPoly S) : IsPoly Sᶜ := by
  obtain ⟨L, rfl⟩ := hS
  exact ⟨complPolyList L, (complPolyList_spec L).2.symm⟩

theorem isPoly_diff {k : ℕ} {S₁ S₂ : Set (Fin k → ℤ)} (h₁ : IsPoly S₁) (h₂ : IsPoly S₂) :
    IsPoly (S₁ \ S₂) :=
  isPoly_inter h₁ (isPoly_compl h₂)

theorem isDisjPoly_of_isPoly {k : ℕ} {S : Set (Fin k → ℤ)} (hS : IsPoly S) : IsDisjPoly S := by
  obtain ⟨L, rfl⟩ := hS
  refine ⟨complPolyList (complPolyList L), (complPolyList_spec _).1, ?_⟩
  rw [(complPolyList_spec _).2, (complPolyList_spec L).2, compl_compl]

/-! ### Section 2: Normalizing Last Variable & Cooper's Quantifier Elimination -/

structure NormLast (k : ℕ) where
  base : BasicPoly k
  scale : ℕ
  hscale : 0 < scale
  low : List (AffForm k)
  up : List (AffForm k)
  cg : List (ℕ × AffForm k)

def NormLast.holds {k : ℕ} (N : NormLast k) (y : Fin k → ℤ) (z' : ℤ) : Prop :=
  y ∈ N.base.toSet ∧
    (∀ A ∈ N.low, evalAff A y ≤ z') ∧
    (∀ U ∈ N.up, z' ≤ evalAff U y) ∧
    (∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ z' + evalAff c.2 y)

def scaleLast {k : ℕ} (B : BasicPoly (k + 1)) : ℕ :=
  ((B.ineqs.filter (fun f => decide (f.1 (Fin.last k) ≠ 0))).map
    (fun f => (f.1 (Fin.last k)).natAbs)).prod *
  ((B.congs.filter (fun c => decide (c.2.1 (Fin.last k) ≠ 0))).map
    (fun c => (c.2.1 (Fin.last k)).natAbs)).prod

theorem scaleLast_pos {k : ℕ} (B : BasicPoly (k + 1)) : 0 < scaleLast B := by
  apply Nat.mul_pos
  · apply List.prod_pos
    intro m hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    exact Int.natAbs_pos.mpr (of_decide_eq_true (List.mem_filter.mp hf).2)
  · apply List.prod_pos
    intro m hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact Int.natAbs_pos.mpr (of_decide_eq_true (List.mem_filter.mp hc).2)

def normalizeBasicLast {k : ℕ} (B : BasicPoly (k + 1)) : NormLast k :=
  let nzIneq := B.ineqs.filter (fun f => decide (f.1 (Fin.last k) ≠ 0))
  let zIneq := B.ineqs.filter (fun f => decide (f.1 (Fin.last k) = 0))
  let nzCong := B.congs.filter (fun c => decide (c.2.1 (Fin.last k) ≠ 0))
  let zCong := B.congs.filter (fun c => decide (c.2.1 (Fin.last k) = 0))
  let L := scaleLast B
  let base : BasicPoly k :=
    ⟨zIneq.map (fun f => (f.1 ∘ Fin.castSucc, f.2)),
     zCong.map (fun c => (c.1, (c.2.1 ∘ Fin.castSucc, c.2.2)))⟩
  let low : List (AffForm k) :=
    (nzIneq.filter (fun f => decide (0 < f.1 (Fin.last k)))).map fun f =>
      affScale (-((L / (f.1 (Fin.last k)).natAbs : ℕ) : ℤ)) (f.1 ∘ Fin.castSucc, f.2)
  let up : List (AffForm k) :=
    (nzIneq.filter (fun f => decide (f.1 (Fin.last k) < 0))).map fun f =>
      affScale ((L / (f.1 (Fin.last k)).natAbs : ℕ) : ℤ) (f.1 ∘ Fin.castSucc, f.2)
  let cgScaled : List (ℕ × AffForm k) :=
    nzCong.map fun c =>
      let a := c.2.1 (Fin.last k)
      let q : ℕ := L / a.natAbs
      let f' : AffForm k := (c.2.1 ∘ Fin.castSucc, c.2.2)
      if 0 < a then
        (q * (c.1 + 1) - 1, affScale (q : ℤ) f')
      else
        (q * (c.1 + 1) - 1, affScale (-(q : ℤ)) f')
  ⟨base, L, scaleLast_pos B, low, up, (L - 1, affConst k 0) :: cgScaled⟩

theorem mul_div_natAbs_pos {L : ℕ} {a : ℤ} (ha : 0 < a) (hdvd : a.natAbs ∣ L) :
    ((L / a.natAbs : ℕ) : ℤ) * a = (L : ℤ) := by
  have h1 : (L / a.natAbs) * a.natAbs = L := Nat.div_mul_cancel hdvd
  have h1' : ((L / a.natAbs : ℕ) : ℤ) * (a.natAbs : ℤ) = (L : ℤ) := by exact_mod_cast h1
  rwa [Int.natAbs_of_nonneg ha.le] at h1'

theorem mul_div_natAbs_neg {L : ℕ} {a : ℤ} (ha : a < 0) (hdvd : a.natAbs ∣ L) :
    ((L / a.natAbs : ℕ) : ℤ) * a = -(L : ℤ) := by
  have h1 : (L / a.natAbs) * a.natAbs = L := Nat.div_mul_cancel hdvd
  have h1' : ((L / a.natAbs : ℕ) : ℤ) * (a.natAbs : ℤ) = (L : ℤ) := by exact_mod_cast h1
  rw [Int.ofNat_natAbs_of_nonpos ha.le] at h1'
  linarith

theorem normalizeBasicLast_iff {k : ℕ} (B : BasicPoly (k + 1)) (y : Fin k → ℤ) (z : ℤ) :
    Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet ↔
      (normalizeBasicLast B).holds y ((scaleLast B : ℤ) * z) := by
  have hL : 0 < scaleLast B := scaleLast_pos B
  have hdvd_ineq : ∀ f ∈ B.ineqs, f.1 (Fin.last k) ≠ 0 →
      (f.1 (Fin.last k)).natAbs ∣ scaleLast B := by
    intro f hf hne
    unfold scaleLast
    apply dvd_mul_of_dvd_left
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hne⟩, rfl⟩
  have hdvd_cong : ∀ c ∈ B.congs, c.2.1 (Fin.last k) ≠ 0 →
      (c.2.1 (Fin.last k)).natAbs ∣ scaleLast B := by
    intro c hc hne
    unfold scaleLast
    apply dvd_mul_of_dvd_right
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hne⟩, rfl⟩
  constructor
  · rintro ⟨hi, hc⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro f0 hf0
      simp only [normalizeBasicLast, List.mem_map, List.mem_filter] at hf0
      obtain ⟨f, ⟨hfB, hfz⟩, rfl⟩ := hf0
      have hz0 : f.1 (Fin.last k) = 0 := of_decide_eq_true hfz
      have h := hi f hfB
      rw [evalAff_snoc, hz0, zero_mul, zero_add] at h
      exact h
    · intro c0 hc0
      simp only [normalizeBasicLast, List.mem_map, List.mem_filter] at hc0
      obtain ⟨c, ⟨hcB, hcz⟩, rfl⟩ := hc0
      have hz0 : c.2.1 (Fin.last k) = 0 := of_decide_eq_true hcz
      have h := hc c hcB
      rw [evalAff_snoc, hz0, zero_mul, zero_add] at h
      exact h
    · intro A hA
      simp only [normalizeBasicLast, List.mem_map, List.mem_filter] at hA
      obtain ⟨f, ⟨⟨hfB, _⟩, hfpos⟩, rfl⟩ := hA
      have hpos : 0 < f.1 (Fin.last k) := of_decide_eq_true hfpos
      have hdvd := hdvd_ineq f hfB hpos.ne'
      set q : ℕ := scaleLast B / (f.1 (Fin.last k)).natAbs
      have hqa : (q : ℤ) * f.1 (Fin.last k) = (scaleLast B : ℤ) := mul_div_natAbs_pos hpos hdvd
      have h := hi f hfB
      rw [evalAff_snoc] at h
      have hmul : 0 ≤ (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) :=
        mul_nonneg (Nat.cast_nonneg q) h
      have hexp : (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) =
          ((q : ℤ) * f.1 (Fin.last k)) * z + (q : ℤ) * evalAff (f.1 ∘ Fin.castSucc, f.2) y := by
        ring
      rw [hexp, hqa] at hmul
      rw [evalAff_scale]
      linarith
    · intro U hU
      simp only [normalizeBasicLast, List.mem_map, List.mem_filter] at hU
      obtain ⟨f, ⟨⟨hfB, _⟩, hfneg⟩, rfl⟩ := hU
      have hneg : f.1 (Fin.last k) < 0 := of_decide_eq_true hfneg
      have hdvd := hdvd_ineq f hfB hneg.ne
      set q : ℕ := scaleLast B / (f.1 (Fin.last k)).natAbs
      have hqa : (q : ℤ) * f.1 (Fin.last k) = -(scaleLast B : ℤ) := mul_div_natAbs_neg hneg hdvd
      have h := hi f hfB
      rw [evalAff_snoc] at h
      have hmul : 0 ≤ (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) :=
        mul_nonneg (Nat.cast_nonneg q) h
      have hexp : (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) =
          ((q : ℤ) * f.1 (Fin.last k)) * z + (q : ℤ) * evalAff (f.1 ∘ Fin.castSucc, f.2) y := by
        ring
      rw [hexp, hqa] at hmul
      rw [evalAff_scale]
      linarith
    · intro c hcm
      simp only [normalizeBasicLast, List.mem_cons, List.mem_map, List.mem_filter] at hcm
      rcases hcm with rfl | ⟨c0, ⟨hcB, hcne⟩, rfl⟩
      · dsimp only
        rw [Nat.sub_add_cancel hL, evalAff_const, add_zero]
        exact dvd_mul_right (scaleLast B : ℤ) z
      · have hne : c0.2.1 (Fin.last k) ≠ 0 := of_decide_eq_true hcne
        have hdvd := hdvd_cong c0 hcB hne
        set a := c0.2.1 (Fin.last k)
        set q : ℕ := scaleLast B / a.natAbs
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hL hdvd) (Int.natAbs_pos.mpr hne)
        have hqm_pos : 0 < q * (c0.1 + 1) := Nat.mul_pos hq_pos (Nat.succ_pos _)
        have h := hc c0 hcB
        rw [evalAff_snoc] at h
        have hmul : ((q * (c0.1 + 1) : ℕ) : ℤ) ∣
            (q : ℤ) * (a * z + evalAff (c0.2.1 ∘ Fin.castSucc, c0.2.2) y) := by
          rw [Nat.cast_mul]
          exact mul_dvd_mul_left (q : ℤ) h
        split_ifs with hpos
        · dsimp only
          rw [Nat.sub_add_cancel hqm_pos, evalAff_scale]
          have hqa : (q : ℤ) * a = (scaleLast B : ℤ) := mul_div_natAbs_pos hpos hdvd
          have heq : (q : ℤ) * (a * z + evalAff (c0.2.1 ∘ Fin.castSucc, c0.2.2) y) =
              (scaleLast B : ℤ) * z + (q : ℤ) * evalAff (c0.2.1 ∘ Fin.castSucc, c0.2.2) y := by
            linear_combination z * hqa
          rwa [heq] at hmul
        · dsimp only
          rw [Nat.sub_add_cancel hqm_pos, evalAff_scale]
          have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          have hqa : (q : ℤ) * a = -(scaleLast B : ℤ) := mul_div_natAbs_neg hneg hdvd
          have heq : -((q : ℤ) * (a * z + evalAff (c0.2.1 ∘ Fin.castSucc, c0.2.2) y)) =
              (scaleLast B : ℤ) * z + -(q : ℤ) * evalAff (c0.2.1 ∘ Fin.castSucc, c0.2.2) y := by
            linear_combination -z * hqa
          rw [← dvd_neg, heq] at hmul
          exact hmul
  · rintro ⟨⟨hbase_i, hbase_c⟩, hlow, hup, hcg⟩
    refine ⟨fun f hfB => ?_, fun c hcB => ?_⟩
    · rw [evalAff_snoc]
      rcases lt_trichotomy (f.1 (Fin.last k)) 0 with hneg | hz0 | hpos
      · have hne : f.1 (Fin.last k) ≠ 0 := hneg.ne
        have hdvd := hdvd_ineq f hfB hne
        set q : ℕ := scaleLast B / (f.1 (Fin.last k)).natAbs
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hL hdvd) (Int.natAbs_pos.mpr hne)
        have hmem : affScale (q : ℤ) (f.1 ∘ Fin.castSucc, f.2) ∈ (normalizeBasicLast B).up := by
          simp only [normalizeBasicLast, List.mem_map, List.mem_filter]
          exact ⟨f, ⟨⟨hfB, decide_eq_true hne⟩, decide_eq_true hneg⟩, rfl⟩
        have hu := hup _ hmem
        rw [evalAff_scale] at hu
        have hqa : (q : ℤ) * f.1 (Fin.last k) = -(scaleLast B : ℤ) := mul_div_natAbs_neg hneg hdvd
        have hmul : 0 ≤ (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) := by
          have hexp : (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) =
              ((q : ℤ) * f.1 (Fin.last k)) * z + (q : ℤ) * evalAff (f.1 ∘ Fin.castSucc, f.2) y := by
            ring
          rw [hexp, hqa]
          linarith
        exact nonneg_of_mul_nonneg_right hmul (by exact_mod_cast hq_pos)
      · rw [hz0, zero_mul, zero_add]
        apply hbase_i (f.1 ∘ Fin.castSucc, f.2)
        simp only [normalizeBasicLast, List.mem_map, List.mem_filter]
        exact ⟨f, ⟨hfB, decide_eq_true hz0⟩, rfl⟩
      · have hne : f.1 (Fin.last k) ≠ 0 := hpos.ne'
        have hdvd := hdvd_ineq f hfB hne
        set q : ℕ := scaleLast B / (f.1 (Fin.last k)).natAbs
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hL hdvd) (Int.natAbs_pos.mpr hne)
        have hmem : affScale (-(q : ℤ)) (f.1 ∘ Fin.castSucc, f.2) ∈ (normalizeBasicLast B).low := by
          simp only [normalizeBasicLast, List.mem_map, List.mem_filter]
          exact ⟨f, ⟨⟨hfB, decide_eq_true hne⟩, decide_eq_true hpos⟩, rfl⟩
        have hl := hlow _ hmem
        rw [evalAff_scale] at hl
        have hqa : (q : ℤ) * f.1 (Fin.last k) = (scaleLast B : ℤ) := mul_div_natAbs_pos hpos hdvd
        have hmul : 0 ≤ (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) := by
          have hexp : (q : ℤ) * (f.1 (Fin.last k) * z + evalAff (f.1 ∘ Fin.castSucc, f.2) y) =
              ((q : ℤ) * f.1 (Fin.last k)) * z + (q : ℤ) * evalAff (f.1 ∘ Fin.castSucc, f.2) y := by
            ring
          rw [hexp, hqa]
          linarith
        exact nonneg_of_mul_nonneg_right hmul (by exact_mod_cast hq_pos)
    · rw [evalAff_snoc]
      by_cases hz0 : c.2.1 (Fin.last k) = 0
      · rw [hz0, zero_mul, zero_add]
        apply hbase_c (c.1, (c.2.1 ∘ Fin.castSucc, c.2.2))
        simp only [normalizeBasicLast, List.mem_map, List.mem_filter]
        exact ⟨c, ⟨hcB, decide_eq_true hz0⟩, rfl⟩
      · have hdvd := hdvd_cong c hcB hz0
        set a := c.2.1 (Fin.last k)
        set q : ℕ := scaleLast B / a.natAbs
        have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hL hdvd) (Int.natAbs_pos.mpr hz0)
        have hqm_pos : 0 < q * (c.1 + 1) := Nat.mul_pos hq_pos (Nat.succ_pos _)
        have hmem : (if 0 < a then (q * (c.1 + 1) - 1, affScale (q : ℤ) (c.2.1 ∘ Fin.castSucc, c.2.2))
            else (q * (c.1 + 1) - 1, affScale (-(q : ℤ)) (c.2.1 ∘ Fin.castSucc, c.2.2))) ∈
              (normalizeBasicLast B).cg := by
          simp only [normalizeBasicLast, List.mem_cons, List.mem_map, List.mem_filter]
          exact Or.inr ⟨c, ⟨hcB, decide_eq_true hz0⟩, rfl⟩
        have hcg_item := hcg _ hmem
        split_ifs at hcg_item with hpos
        · dsimp only at hcg_item
          rw [Nat.sub_add_cancel hqm_pos, evalAff_scale] at hcg_item
          have hqa : (q : ℤ) * a = (scaleLast B : ℤ) := mul_div_natAbs_pos hpos hdvd
          have heq : (scaleLast B : ℤ) * z + (q : ℤ) * evalAff (c.2.1 ∘ Fin.castSucc, c.2.2) y =
              (q : ℤ) * (a * z + evalAff (c.2.1 ∘ Fin.castSucc, c.2.2) y) := by
            linear_combination -z * hqa
          rw [heq, Nat.cast_mul] at hcg_item
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hq_pos.ne')).mp hcg_item
        · dsimp only at hcg_item
          rw [Nat.sub_add_cancel hqm_pos, evalAff_scale] at hcg_item
          have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz0
          have hqa : (q : ℤ) * a = -(scaleLast B : ℤ) := mul_div_natAbs_neg hneg hdvd
          have heq : (scaleLast B : ℤ) * z + -(q : ℤ) * evalAff (c.2.1 ∘ Fin.castSucc, c.2.2) y =
              -((q : ℤ) * (a * z + evalAff (c.2.1 ∘ Fin.castSucc, c.2.2) y)) := by
            linear_combination z * hqa
          rw [heq, dvd_neg, Nat.cast_mul] at hcg_item
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hq_pos.ne')).mp hcg_item

theorem exists_z_iff_normLast {k : ℕ} (B : BasicPoly (k + 1)) (y : Fin k → ℤ) :
    (∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet) ↔
      ∃ z' : ℤ, (normalizeBasicLast B).holds y z' := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(scaleLast B : ℤ) * z, (normalizeBasicLast_iff B y z).mp hz⟩
  · rintro ⟨z', hz'⟩
    have hdvd : ((scaleLast B : ℕ) : ℤ) ∣ z' := by
      have h := hz'.2.2.2 (scaleLast B - 1, affConst k 0) (by simp [normalizeBasicLast])
      rwa [Nat.sub_add_cancel (scaleLast_pos B), evalAff_const, add_zero] at h
    obtain ⟨z, rfl⟩ := hdvd
    exact ⟨z, (normalizeBasicLast_iff B y z).mpr hz'⟩

def substNormLast {k : ℕ} (N : NormLast k) (t : AffForm k) : BasicPoly k :=
  N.base.inter
    ⟨(N.low.map fun A => affSub t A) ++ (N.up.map fun U => affSub U t),
     N.cg.map fun c => (c.1, affAdd t c.2)⟩

theorem mem_substNormLast {k : ℕ} (N : NormLast k) (t : AffForm k) (y : Fin k → ℤ) :
    y ∈ (substNormLast N t).toSet ↔ N.holds y (evalAff t y) := by
  rw [substNormLast, BasicPoly.toSet_inter, Set.mem_inter_iff]
  unfold NormLast.holds
  constructor
  · rintro ⟨hbase, hrest⟩
    simp only [BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hrest
    refine ⟨hbase, fun A hA => ?_, fun U hU => ?_, fun c hcm => ?_⟩
    · have h := hrest.1 (affSub t A) (Or.inl ⟨A, hA, rfl⟩)
      rw [evalAff_sub] at h; omega
    · have h := hrest.1 (affSub U t) (Or.inr ⟨U, hU, rfl⟩)
      rw [evalAff_sub] at h; omega
    · have h := hrest.2 (c.1, affAdd t c.2) ⟨c, hcm, rfl⟩
      rwa [evalAff_add] at h
  · rintro ⟨hbase, hlow, hup, hcg⟩
    refine ⟨hbase, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_map] at hf
      rcases hf with ⟨A, hA, rfl⟩ | ⟨U, hU, rfl⟩
      · rw [evalAff_sub]; have := hlow A hA; omega
      · rw [evalAff_sub]; have := hup U hU; omega
    · intro c' hc'
      simp only [List.mem_map] at hc'
      obtain ⟨c, hcm, rfl⟩ := hc'
      dsimp only
      rw [evalAff_add]
      exact hcg c hcm

theorem list_toFinset_nonempty {α : Type*} [DecidableEq α] {l : List α} (hl : l ≠ []) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => contradiction
  | cons a _ => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩

theorem isPoly_exists_basic_last {k : ℕ} (B : BasicPoly (k + 1)) :
    IsPoly {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet} := by
  classical
  set N := normalizeBasicLast B
  let M : ℕ := (N.cg.map (fun c => c.1 + 1)).prod
  have hM : 0 < M := by
    apply List.prod_pos
    intro m hm
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.succ_pos _
  have hdvdM : ∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ (M : ℤ) := by
    intro c hcm
    exact_mod_cast List.dvd_prod (List.mem_map.mpr ⟨c, hcm, rfl⟩)
  by_cases hlow_empty : N.low = []
  · have hEq : {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet} =
        ⋃ r ∈ Finset.range M,
          (N.base.inter ⟨[], N.cg.map fun c => (c.1, affAdd (affConst k (r : ℤ)) c.2)⟩).toSet := by
      ext y
      simp only [Set.mem_ofPred_eq, exists_z_iff_normLast, Set.mem_iUnion, Finset.mem_range,
        BasicPoly.toSet_inter, Set.mem_inter_iff]
      constructor
      · rintro ⟨z', hbase, -, -, hcg⟩
        let rem := z' % (M : ℤ)
        have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hrem1 : rem < (M : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
        refine ⟨rem.toNat, by omega, hbase, fun f hf => by simp at hf, ?_⟩
        intro c' hc'
        simp only [List.mem_map] at hc'
        obtain ⟨c, hcm, rfl⟩ := hc'
        dsimp only
        rw [evalAff_add, evalAff_const]
        have hr_eq : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
        rw [hr_eq]
        have hdiff : ((c.1 + 1 : ℕ) : ℤ) ∣ z' - rem :=
          dvd_trans (hdvdM c hcm) (dvd_sub_emod z' (M : ℤ))
        have h1 := dvd_sub (hcg c hcm) hdiff
        have h2 : (z' + evalAff c.2 y) - (z' - rem) = rem + evalAff c.2 y := by ring
        rwa [h2] at h1
      · rintro ⟨r, _, hbase, hx⟩
        simp only [BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_map] at hx
        by_cases hup_empty : N.up = []
        · refine ⟨(r : ℤ), hbase, ?_, ?_, fun c hcm => ?_⟩
          · intro A hA; rw [hlow_empty] at hA; simp at hA
          · intro U hU; rw [hup_empty] at hU; simp at hU
          · have h := hx.2 (c.1, affAdd (affConst k (r : ℤ)) c.2) ⟨c, hcm, rfl⟩
            rwa [evalAff_add, evalAff_const] at h
        · have hup_ne : N.up.toFinset.Nonempty := list_toFinset_nonempty hup_empty
          let bmin : ℤ := N.up.toFinset.inf' hup_ne (fun U => evalAff U y)
          let K : ℕ := ((r : ℤ) - bmin).toNat + 1
          let z' : ℤ := (r : ℤ) - (K : ℤ) * (M : ℤ)
          refine ⟨z', hbase, ?_, fun U hU => ?_, fun c hcm => ?_⟩
          · intro A hA; rw [hlow_empty] at hA; simp at hA
          · have hb : bmin ≤ evalAff U y := Finset.inf'_le _ (List.mem_toFinset.mpr hU)
            have hKM : (K : ℤ) ≤ (K : ℤ) * (M : ℤ) :=
              le_mul_of_one_le_right (Nat.cast_nonneg K) (by exact_mod_cast hM)
            omega
          · have h := hx.2 (c.1, affAdd (affConst k (r : ℤ)) c.2) ⟨c, hcm, rfl⟩
            rw [evalAff_add, evalAff_const] at h
            have hdM : ((c.1 + 1 : ℕ) : ℤ) ∣ (K : ℤ) * (M : ℤ) :=
              dvd_mul_of_dvd_right (hdvdM c hcm) _
            have hsub := dvd_sub h hdM
            have heq : ((r : ℤ) + evalAff c.2 y) - (K : ℤ) * (M : ℤ) = z' + evalAff c.2 y := by
              dsimp [z']; ring
            rwa [heq] at hsub
    rw [hEq]
    exact isPoly_biUnion _ _ fun r _ => isPoly_basic _
  · have hlow_ne : N.low.toFinset.Nonempty := list_toFinset_nonempty hlow_empty
    have hEq : {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet} =
        ⋃ A ∈ N.low.toFinset, ⋃ r ∈ Finset.range M,
          (substNormLast N (affAdd A (affConst k (r : ℤ)))).toSet := by
      ext y
      simp only [Set.mem_ofPred_eq, exists_z_iff_normLast, Set.mem_iUnion, List.mem_toFinset,
        Finset.mem_range, mem_substNormLast, evalAff_add, evalAff_const]
      constructor
      · rintro ⟨z', hbase, hlow, hup, hcg⟩
        obtain ⟨A₀, hA₀_mem, hA₀_max⟩ :=
          Finset.exists_max_image N.low.toFinset (fun A => evalAff A y) hlow_ne
        have hA₀_list : A₀ ∈ N.low := List.mem_toFinset.mp hA₀_mem
        let a₀ := evalAff A₀ y
        have ha₀_le : a₀ ≤ z' := hlow A₀ hA₀_list
        let rem := (z' - a₀) % (M : ℤ)
        have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hrem1 : rem < (M : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
        refine ⟨A₀, hA₀_list, rem.toNat, by omega, hbase, ?_, ?_, ?_⟩
        · intro A hA
          have hle := hA₀_max A (List.mem_toFinset.mpr hA)
          change evalAff A y ≤ a₀ at hle
          omega
        · intro U hU
          have hu := hup U hU
          have hr_eq : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
          rw [hr_eq]
          have hdiv_nonneg : 0 ≤ (z' - a₀) / (M : ℤ) :=
            Int.ediv_nonneg (by omega) (by omega)
          have hmod_le : rem ≤ z' - a₀ := by
            have h := Int.emod_add_mul_ediv (z' - a₀) (M : ℤ)
            have hmul_nonneg : 0 ≤ (M : ℤ) * ((z' - a₀) / (M : ℤ)) :=
              mul_nonneg (by omega) hdiv_nonneg
            linarith
          linarith
        · intro c hcm
          have hr_eq : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
          rw [hr_eq]
          have hdiff : ((c.1 + 1 : ℕ) : ℤ) ∣ (z' - a₀) - rem :=
            dvd_trans (hdvdM c hcm) (dvd_sub_emod (z' - a₀) (M : ℤ))
          have h1 := dvd_sub (hcg c hcm) hdiff
          have h2 : (z' + evalAff c.2 y) - ((z' - a₀) - rem) = a₀ + rem + evalAff c.2 y := by ring
          rwa [h2] at h1
      · rintro ⟨A, _, r, _, hholds⟩
        exact ⟨evalAff A y + (r : ℤ), hholds⟩
    rw [hEq]
    exact isPoly_biUnion _ _ fun A _ => isPoly_biUnion _ _ fun r _ => isPoly_basic _

theorem isPoly_exists_last {k : ℕ} {S : Set (Fin (k + 1) → ℤ)} (hS : IsPoly S) :
    IsPoly {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ S} := by
  classical
  obtain ⟨L, rfl⟩ := hS
  induction L with
  | nil =>
    convert isPoly_empty k
    ext y; simp [polyUnion]
  | cons B rest ih =>
    have hEq : {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ polyUnion (B :: rest)} =
        {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet} ∪
        {y : Fin k → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) y z ∈ polyUnion rest} := by
      ext y
      simp only [polyUnion_cons, Set.mem_union, Set.mem_ofPred_eq, exists_or]
    rw [hEq]
    exact isPoly_union (isPoly_exists_basic_last B) ih

def appendVec {k : ℕ} : ∀ {r : ℕ}, (Fin k → ℤ) → (Fin r → ℤ) → (Fin (k + r) → ℤ)
  | 0, y, _ => y
  | _ + 1, y, u => Fin.snoc (α := fun _ => ℤ) (appendVec y (u ∘ Fin.castSucc)) (u (Fin.last _))

theorem appendVec_left {k r : ℕ} (y : Fin k → ℤ) (i : Fin k) :
    ∀ (u : Fin r → ℤ), appendVec y u (Fin.castAdd r i) = y i := by
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro u
    have hcast : Fin.castAdd (r + 1) i = (Fin.castAdd r i).castSucc := rfl
    change Fin.snoc (α := fun _ => ℤ) (appendVec y (u ∘ Fin.castSucc)) (u (Fin.last r))
      (Fin.castAdd (r + 1) i) = y i
    rw [hcast, Fin.snoc_castSucc, ih]

theorem appendVec_right {k : ℕ} :
    ∀ {r : ℕ} (y : Fin k → ℤ) (u : Fin r → ℤ) (j : Fin r),
      appendVec y u (Fin.natAdd k j) = u j
  | 0, _, _, j => Fin.elim0 j
  | r + 1, y, u, j => by
    change Fin.snoc (α := fun _ => ℤ) (appendVec y (u ∘ Fin.castSucc)) (u (Fin.last r))
      (Fin.natAdd k j) = u j
    induction j using Fin.lastCases with
    | last =>
      have hlast : Fin.natAdd k (Fin.last r) = Fin.last (k + r) := by ext; simp
      rw [hlast, Fin.snoc_last]
    | cast j₀ =>
      have hcast : Fin.natAdd k j₀.castSucc = (Fin.natAdd k j₀).castSucc := by ext; simp
      rw [hcast, Fin.snoc_castSucc, appendVec_right]
      rfl

theorem isPoly_exists_vec {k : ℕ} :
    ∀ (r : ℕ) {S : Set (Fin (k + r) → ℤ)}, IsPoly S →
      IsPoly {y : Fin k → ℤ | ∃ u : Fin r → ℤ, appendVec y u ∈ S} := by
  intro r
  induction r with
  | zero =>
    intro S hS
    have hEq : {y : Fin k → ℤ | ∃ u : Fin 0 → ℤ, appendVec y u ∈ S} = S := by
      ext y
      simp only [Set.mem_ofPred_eq, appendVec]
      exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨Fin.elim0, hy⟩⟩
    rwa [hEq]
  | succ r ih =>
    intro S hS
    have hex1 : IsPoly {w : Fin (k + r) → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) w z ∈ S} :=
      isPoly_exists_last hS
    have hex2 := ih hex1
    have hEq : {y : Fin k → ℤ | ∃ u : Fin (r + 1) → ℤ, appendVec y u ∈ S} =
        {y : Fin k → ℤ | ∃ u : Fin r → ℤ, appendVec y u ∈
          {w : Fin (k + r) → ℤ | ∃ z : ℤ, Fin.snoc (α := fun _ => ℤ) w z ∈ S}} := by
      ext y
      simp only [Set.mem_ofPred_eq, appendVec]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u ∘ Fin.castSucc, u (Fin.last r), hu⟩
      · rintro ⟨u₀, z, hz⟩
        refine ⟨Fin.snoc (α := fun _ => ℤ) u₀ z, ?_⟩
        have hsub : (Fin.snoc (α := fun _ => ℤ) u₀ z) ∘ Fin.castSucc = u₀ := by
          ext j; simp
        have hlast : Fin.snoc (α := fun _ => ℤ) u₀ z (Fin.last r) = z := by
          simp
        rw [hsub, hlast]
        exact hz
    rwa [hEq]


/-! ### Section 3: Faulhaber, Piecewise-Polyhedral Polynomials, and Bounded Fiber Counting -/

open OMA.S_arxiv_2610_37334
open OMA.R_arxiv_2610_37334_R1

abbrev MonSum (k : ℕ) := List (ℚ × (Fin k → ℕ))

def evalMon {k : ℕ} (m : ℚ × (Fin k → ℕ)) (y : Fin k → ℤ) : ℚ :=
  m.1 * ∏ i : Fin k, (y i : ℚ) ^ m.2 i

def evalMonSum {k : ℕ} (P : MonSum k) (y : Fin k → ℤ) : ℚ :=
  (P.map (fun m => evalMon m y)).sum

def monSumConst (k : ℕ) (c : ℚ) : MonSum k := [(c, 0)]

def monSumAdd {k : ℕ} (P Q : MonSum k) : MonSum k := P ++ Q

def monSumScale {k : ℕ} (c : ℚ) (P : MonSum k) : MonSum k :=
  P.map (fun m => (c * m.1, m.2))

def monSumSub {k : ℕ} (P Q : MonSum k) : MonSum k :=
  monSumAdd P (monSumScale (-1) Q)

def monSumMul {k : ℕ} (P Q : MonSum k) : MonSum k :=
  P.flatMap (fun m₁ => Q.map (fun m₂ => (m₁.1 * m₂.1, m₁.2 + m₂.2)))

def monSumPow {k : ℕ} (P : MonSum k) : ℕ → MonSum k
  | 0 => monSumConst k 1
  | d + 1 => monSumMul P (monSumPow P d)

def finSumMonSum {k n : ℕ} (g : Fin n → MonSum k) : MonSum k :=
  (List.ofFn g).flatten

theorem evalMonSum_const {k : ℕ} (c : ℚ) (y : Fin k → ℤ) :
    evalMonSum (monSumConst k c) y = c := by
  simp [evalMonSum, monSumConst, evalMon]

theorem evalMonSum_add {k : ℕ} (P Q : MonSum k) (y : Fin k → ℤ) :
    evalMonSum (monSumAdd P Q) y = evalMonSum P y + evalMonSum Q y := by
  simp [evalMonSum, monSumAdd, List.map_append, List.sum_append]

theorem evalMonSum_scale {k : ℕ} (c : ℚ) (P : MonSum k) (y : Fin k → ℤ) :
    evalMonSum (monSumScale c P) y = c * evalMonSum P y := by
  induction P with
  | nil => simp [evalMonSum, monSumScale]
  | cons m tl ih =>
    simp only [monSumScale, List.map_cons, evalMonSum, List.sum_cons, evalMon] at ih ⊢
    rw [ih]
    ring

theorem evalMonSum_sub {k : ℕ} (P Q : MonSum k) (y : Fin k → ℤ) :
    evalMonSum (monSumSub P Q) y = evalMonSum P y - evalMonSum Q y := by
  rw [monSumSub, evalMonSum_add, evalMonSum_scale]
  ring

theorem evalMon_mul {k : ℕ} (m₁ m₂ : ℚ × (Fin k → ℕ)) (y : Fin k → ℤ) :
    evalMon (m₁.1 * m₂.1, m₁.2 + m₂.2) y = evalMon m₁ y * evalMon m₂ y := by
  simp only [evalMon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem sum_map_evalMon_mul {k : ℕ} (m₁ : ℚ × (Fin k → ℕ)) (Q : MonSum k) (y : Fin k → ℤ) :
    ((Q.map fun m₂ => (m₁.1 * m₂.1, m₁.2 + m₂.2)).map fun m => evalMon m y).sum =
      evalMon m₁ y * (Q.map fun m => evalMon m y).sum := by
  induction Q with
  | nil => simp
  | cons m₂ qtl ihq =>
    simp only [List.map_cons, List.sum_cons, evalMon_mul]
    rw [ihq]
    ring

theorem evalMonSum_mul {k : ℕ} (P Q : MonSum k) (y : Fin k → ℤ) :
    evalMonSum (monSumMul P Q) y = evalMonSum P y * evalMonSum Q y := by
  induction P with
  | nil => simp [evalMonSum, monSumMul]
  | cons m₁ tl ih =>
    simp only [monSumMul, List.flatMap_cons, evalMonSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [sum_map_evalMon_mul, ih]
    ring

theorem evalMonSum_pow {k : ℕ} (P : MonSum k) (d : ℕ) (y : Fin k → ℤ) :
    evalMonSum (monSumPow P d) y = (evalMonSum P y) ^ d := by
  induction d with
  | zero => simp [monSumPow, evalMonSum_const]
  | succ d ih =>
    simp only [monSumPow, evalMonSum_mul, ih, pow_succ']

theorem evalMonSum_finSum {k n : ℕ} (g : Fin n → MonSum k) (y : Fin k → ℤ) :
    evalMonSum (finSumMonSum g) y = ∑ j : Fin n, evalMonSum (g j) y := by
  induction n with
  | zero => simp [finSumMonSum, evalMonSum]
  | succ n ih =>
    unfold finSumMonSum
    rw [List.ofFn_succ, List.flatten_cons, Fin.sum_univ_succ]
    change evalMonSum (monSumAdd (g 0) (finSumMonSum (fun j => g j.succ))) y = _
    rw [evalMonSum_add, ih]

def affRatMonSum {k : ℕ} (α : ℚ) (f : AffForm k) (β : ℚ) : MonSum k :=
  monSumAdd
    (finSumMonSum fun i : Fin k => [((α * (f.1 i : ℚ)), Pi.single i 1)])
    (monSumConst k (α * (f.2 : ℚ) + β))

theorem evalMonSum_affRat {k : ℕ} (α : ℚ) (f : AffForm k) (β : ℚ) (y : Fin k → ℤ) :
    evalMonSum (affRatMonSum α f β) y = α * (evalAff f y : ℚ) + β := by
  rw [affRatMonSum, evalMonSum_add, evalMonSum_finSum, evalMonSum_const]
  have hterm : ∀ i : Fin k,
      evalMonSum [((α * (f.1 i : ℚ)), Pi.single i 1)] y = α * ((f.1 i : ℚ) * (y i : ℚ)) := by
    intro i
    simp only [evalMonSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      evalMon]
    have hprod : (∏ j : Fin k, (y j : ℚ) ^ (Pi.single i 1 : Fin k → ℕ) j) = (y i : ℚ) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj 1, pow_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hprod, mul_assoc]
  simp only [hterm, ← Finset.mul_sum, evalAff, Int.cast_add, Int.cast_sum, Int.cast_mul]
  ring

def compPolyMonSum {k : ℕ} (F : Polynomial ℚ) (P : MonSum k) : MonSum k :=
  finSumMonSum fun j : Fin (F.natDegree + 1) => monSumScale (F.coeff j.1) (monSumPow P j.1)

theorem evalMonSum_compPoly {k : ℕ} (F : Polynomial ℚ) (P : MonSum k) (y : Fin k → ℤ) :
    evalMonSum (compPolyMonSum F P) y = F.eval (evalMonSum P y) := by
  rw [compPolyMonSum, evalMonSum_finSum, Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalMonSum_scale, evalMonSum_pow]

-- Faulhaber's polynomial existence
theorem exists_faulhaber (d : ℕ) :
    ∃ F : Polynomial ℚ, ∀ N : ℕ, ∑ q ∈ Finset.range N, (q : ℚ) ^ d = F.eval (N : ℚ) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    let G : Fin d → Polynomial ℚ := fun j => Classical.choose (ih j.1 j.2)
    have hG : ∀ (j : Fin d) (N : ℕ), ∑ q ∈ Finset.range N, (q : ℚ) ^ j.1 = (G j).eval (N : ℚ) :=
      fun j => Classical.choose_spec (ih j.1 j.2)
    let F : Polynomial ℚ :=
      Polynomial.C ((d + 1 : ℚ)⁻¹) *
        (Polynomial.X ^ (d + 1) -
          ∑ j : Fin d, Polynomial.C (Nat.choose (d + 1) j.1 : ℚ) * G j)
    refine ⟨F, fun N => ?_⟩
    have htele : ∑ q ∈ Finset.range N, (((q : ℚ) + 1) ^ (d + 1) - (q : ℚ) ^ (d + 1)) =
        (N : ℚ) ^ (d + 1) := by
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [Finset.sum_range_succ, ihN, Nat.cast_add, Nat.cast_one]
        ring
    have hbinom : ∀ q : ℕ, ((q : ℚ) + 1) ^ (d + 1) - (q : ℚ) ^ (d + 1) =
        (d + 1 : ℚ) * (q : ℚ) ^ d +
          ∑ j : Fin d, (Nat.choose (d + 1) j.1 : ℚ) * (q : ℚ) ^ j.1 := by
      intro q
      rw [add_pow (q : ℚ) 1 (d + 1), Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right, ← Fin.sum_univ_eq_sum_range]
      simp only [one_pow, mul_one, Nat.cast_add, Nat.cast_one]
      have hcomm_sum : ∑ x : Fin d, (q : ℚ) ^ x.1 * (Nat.choose (d + 1) x.1 : ℚ) =
          ∑ x : Fin d, (Nat.choose (d + 1) x.1 : ℚ) * (q : ℚ) ^ x.1 :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm_sum]
      ring
    simp_rw [hbinom] at htele
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at htele
    have hinner : ∑ x : Fin d, ∑ y ∈ Finset.range N, (Nat.choose (d + 1) x.1 : ℚ) * (y : ℚ) ^ x.1 =
        ∑ x : Fin d, (Nat.choose (d + 1) x.1 : ℚ) * (G x).eval (N : ℚ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, hG x N]
    rw [hinner] at htele
    simp only [F, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C]
    have hd_ne : (d + 1 : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd_ne
    calc (d + 1 : ℚ) * ∑ q ∈ Finset.range N, (q : ℚ) ^ d
      _ = (N : ℚ) ^ (d + 1) - ∑ x : Fin d, (Nat.choose (d + 1) x.1 : ℚ) * (G x).eval (N : ℚ) := by
        linarith
      _ = (d + 1 : ℚ) * ((d + 1 : ℚ)⁻¹ *
            ((N : ℚ) ^ (d + 1) -
              ∑ x : Fin d, (Nat.choose (d + 1) x.1 : ℚ) * (G x).eval (N : ℚ))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]

theorem exists_prog_power_sum (M r₀ d : ℕ) :
    ∃ H : Polynomial ℚ, ∀ K : ℕ,
      ∑ q ∈ Finset.range K, ((M : ℚ) * (q : ℚ) + (r₀ : ℚ)) ^ d = H.eval (K : ℚ) := by
  let F : Fin (d + 1) → Polynomial ℚ := fun j => Classical.choose (exists_faulhaber j.1)
  have hF : ∀ (j : Fin (d + 1)) (K : ℕ),
      ∑ q ∈ Finset.range K, (q : ℚ) ^ j.1 = (F j).eval (K : ℚ) :=
    fun j => Classical.choose_spec (exists_faulhaber j.1)
  refine ⟨∑ j : Fin (d + 1),
    Polynomial.C ((Nat.choose d j.1 : ℚ) * (M : ℚ) ^ j.1 * (r₀ : ℚ) ^ (d - j.1)) * F j, fun K => ?_⟩
  have hexp : ∀ q : ℕ, ((M : ℚ) * (q : ℚ) + (r₀ : ℚ)) ^ d =
      ∑ j : Fin (d + 1),
        ((Nat.choose d j.1 : ℚ) * (M : ℚ) ^ j.1 * (r₀ : ℚ) ^ (d - j.1)) * (q : ℚ) ^ j.1 := by
    intro q
    rw [add_pow ((M : ℚ) * (q : ℚ)) (r₀ : ℚ) d, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, hF j K]

-- Arithmetic progression sum over [ℓ, u]
theorem sum_Icc_mod_eq {M s t r₀ : ℕ} (hM : 0 < M) (hs : s < M) (ht : t < M) (hr₀ : r₀ < M)
    {ℓ u : ℤ} (hℓ0 : 0 ≤ ℓ) (hℓu : ℓ ≤ u)
    (hℓ_mod : (M : ℤ) ∣ ℓ - (s : ℤ)) (hu_mod : (M : ℤ) ∣ u - (t : ℤ)) (h : ℤ → ℚ) :
    let q₁ : ℤ := (ℓ - (s : ℤ)) / (M : ℤ)
    let q₂ : ℤ := (u - (t : ℤ)) / (M : ℤ)
    let δ_lo : ℤ := if r₀ < s then 1 else 0
    let δ_hi : ℤ := if t < r₀ then 1 else 0
    let a_lo : ℤ := q₁ + δ_lo
    let a_hi : ℤ := q₂ + 1 - δ_hi
    0 ≤ a_lo ∧ a_lo ≤ a_hi ∧
      (∑ z' ∈ (Finset.Icc ℓ u).filter (fun z' => (M : ℤ) ∣ z' - (r₀ : ℤ)), h z') =
        (∑ q ∈ Finset.range a_hi.toNat, h ((M : ℤ) * (q : ℤ) + (r₀ : ℤ))) -
        (∑ q ∈ Finset.range a_lo.toNat, h ((M : ℤ) * (q : ℤ) + (r₀ : ℤ))) := by
  intro q₁ q₂ δ_lo δ_hi a_lo a_hi
  have hℓ_eq : ℓ = (M : ℤ) * q₁ + (s : ℤ) := by
    have h1 := Int.ediv_mul_cancel hℓ_mod
    dsimp [q₁]; linarith
  have hu_eq : u = (M : ℤ) * q₂ + (t : ℤ) := by
    have h1 := Int.ediv_mul_cancel hu_mod
    dsimp [q₂]; linarith
  have hq₁_nonneg : 0 ≤ q₁ := by
    by_contra hneg
    have h1 : q₁ ≤ -1 := by omega
    have h2 : (M : ℤ) * q₁ ≤ (M : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    omega
  have hδ_lo_0 : 0 ≤ δ_lo := by dsimp [δ_lo]; split_ifs <;> omega
  have ha_lo_0 : 0 ≤ a_lo := by dsimp [a_lo]; omega
  have hq₁_le_q₂ : q₁ ≤ q₂ := by
    by_contra hgt
    have h1 : q₂ + 1 ≤ q₁ := by omega
    have h2 : (M : ℤ) * (q₂ + 1) ≤ (M : ℤ) * q₁ :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    have hexp : (M : ℤ) * (q₂ + 1) = (M : ℤ) * q₂ + (M : ℤ) := by ring
    omega
  have ha_lo_le_hi : a_lo ≤ a_hi := by
    dsimp [a_lo, a_hi, δ_lo, δ_hi]
    by_cases hqq : q₁ = q₂
    · have hst : (s : ℤ) ≤ (t : ℤ) := by
        rw [hqq] at hℓ_eq
        linarith
      split_ifs <;> omega
    · split_ifs <;> omega
  refine ⟨ha_lo_0, ha_lo_le_hi, ?_⟩
  have hbij : ∑ z' ∈ (Finset.Icc ℓ u).filter (fun z' => (M : ℤ) ∣ z' - (r₀ : ℤ)), h z' =
      ∑ q ∈ Finset.Ico a_lo.toNat a_hi.toNat, h ((M : ℤ) * (q : ℤ) + (r₀ : ℤ)) := by
    symm
    refine Finset.sum_bij (fun q _ => (M : ℤ) * (q : ℤ) + (r₀ : ℤ)) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Ico] at hq
      have hq_lo : a_lo ≤ (q : ℤ) := by omega
      have hq_hi : (q : ℤ) < a_hi := by omega
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨(q : ℤ), by ring⟩⟩
      · dsimp [a_lo, δ_lo] at hq_lo
        split_ifs at hq_lo with hrs
        · have h1 : (M : ℤ) * (q₁ + 1) ≤ (M : ℤ) * (q : ℤ) :=
            mul_le_mul_of_nonneg_left hq_lo (by omega)
          nlinarith
        · have h1 : (M : ℤ) * q₁ ≤ (M : ℤ) * (q : ℤ) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      · dsimp [a_hi, δ_hi] at hq_hi
        split_ifs at hq_hi with htr
        · have h1 : (M : ℤ) * (q : ℤ) ≤ (M : ℤ) * (q₂ - 1) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          nlinarith
        · have h1 : (M : ℤ) * (q : ℤ) ≤ (M : ℤ) * q₂ :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
    · intro q₁' _ q₂' _ heq
      have hm_ne : (M : ℤ) ≠ 0 := by omega
      have hmul_eq : (M : ℤ) * (q₁' : ℤ) = (M : ℤ) * (q₂' : ℤ) := by linarith
      exact Int.ofNat.inj (mul_left_cancel₀ hm_ne hmul_eq)
    · intro z' hz'
      rw [Finset.mem_filter, Finset.mem_Icc] at hz'
      obtain ⟨⟨hz_lo, hz_hi⟩, q, hzq⟩ := hz'
      have hz_eq : z' = (M : ℤ) * q + (r₀ : ℤ) := by linarith
      have hq_ge_lo : a_lo ≤ q := by
        dsimp [a_lo, δ_lo]
        split_ifs with hrs
        · by_contra hlt
          have h1 : (M : ℤ) * q ≤ (M : ℤ) * q₁ :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · by_contra hlt
          have h1 : (M : ℤ) * q ≤ (M : ℤ) * (q₁ - 1) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          nlinarith
      have hq_lt_hi : q < a_hi := by
        dsimp [a_hi, δ_hi]
        split_ifs with htr
        · by_contra hge
          have h1 : (M : ℤ) * q₂ ≤ (M : ℤ) * q :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · by_contra hge
          have h1 : (M : ℤ) * (q₂ + 1) ≤ (M : ℤ) * q :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          nlinarith
      have hq_nonneg : 0 ≤ q := le_trans ha_lo_0 hq_ge_lo
      refine ⟨q.toNat, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        omega
      · rw [Int.toNat_of_nonneg hq_nonneg]
        exact hz_eq.symm
    · intro _ _; rfl
  rw [hbij]
  have hunion : Finset.range a_lo.toNat ∪ Finset.Ico a_lo.toNat a_hi.toNat =
      Finset.range a_hi.toNat := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a_lo.toNat) (Finset.Ico a_lo.toNat a_hi.toNat) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ico] at hx2
    omega
  have hadd : ∑ q ∈ Finset.range a_lo.toNat ∪ Finset.Ico a_lo.toNat a_hi.toNat,
      h ((M : ℤ) * (q : ℤ) + (r₀ : ℤ)) =
      (∑ q ∈ Finset.range a_lo.toNat, h ((M : ℤ) * (q : ℤ) + (r₀ : ℤ))) +
      (∑ q ∈ Finset.Ico a_lo.toNat a_hi.toNat, h ((M : ℤ) * (q : ℤ) + (r₀ : ℤ))) :=
    Finset.sum_union hdisj
  rw [hunion] at hadd
  linarith

-- Piecewise-Polyhedral Polynomials (PPP)
abbrev PPP (k : ℕ) := List (BasicPoly k × ℚ × (Fin k → ℕ))

noncomputable def evalPPPItem {k : ℕ} (item : BasicPoly k × ℚ × (Fin k → ℕ)) (y : Fin k → ℤ) : ℚ := by
  classical
  exact if y ∈ item.1.toSet then evalMon item.2 y else 0

noncomputable def evalPPP {k : ℕ} (L : PPP k) (y : Fin k → ℤ) : ℚ :=
  (L.map (fun item => evalPPPItem item y)).sum

def IsPPP {k : ℕ} (F : (Fin k → ℤ) → ℚ) : Prop :=
  ∃ L : PPP k, ∀ y, F y = evalPPP L y

theorem isPPP_zero (k : ℕ) : IsPPP (fun _ : Fin k → ℤ => (0 : ℚ)) :=
  ⟨[], fun _ => by simp [evalPPP]⟩

theorem isPPP_add {k : ℕ} {F₁ F₂ : (Fin k → ℤ) → ℚ} (h₁ : IsPPP F₁) (h₂ : IsPPP F₂) :
    IsPPP (fun y => F₁ y + F₂ y) := by
  obtain ⟨L₁, hL₁⟩ := h₁
  obtain ⟨L₂, hL₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun y => ?_⟩
  simp [evalPPP, List.map_append, List.sum_append, hL₁ y, hL₂ y]

theorem isPPP_finsetSum {ι : Type*} {k : ℕ} (s : Finset ι) (F : ι → (Fin k → ℤ) → ℚ)
    (hF : ∀ i ∈ s, IsPPP (F i)) : IsPPP (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPPP_zero k
  | insert a s ha ih =>
    have hEq : (fun y => ∑ i ∈ insert a s, F i y) =
        (fun y => F a y + ∑ i ∈ s, F i y) := by
      ext y; exact Finset.sum_insert ha
    rw [hEq]
    exact isPPP_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

def monSumToPPP {k : ℕ} (B : BasicPoly k) (P : MonSum k) : PPP k :=
  P.map (fun m => (B, m))

theorem evalPPP_monSumToPPP {k : ℕ} (B : BasicPoly k) (P : MonSum k) (y : Fin k → ℤ) :
    evalPPP (monSumToPPP B P) y = by
      classical exact if y ∈ B.toSet then evalMonSum P y else 0 := by
  classical
  induction P with
  | nil => simp [monSumToPPP, evalPPP, evalMonSum]
  | cons m tl ih =>
    simp only [monSumToPPP, List.map_cons, evalPPP, List.sum_cons, evalPPPItem, evalMonSum] at ih ⊢
    rw [ih]
    split_ifs <;> ring

theorem isPPP_monSumOnBasic {k : ℕ} (B : BasicPoly k) (P : MonSum k) :
    IsPPP (fun y => by classical exact if y ∈ B.toSet then evalMonSum P y else 0) :=
  ⟨monSumToPPP B P, fun y => (evalPPP_monSumToPPP B P y).symm⟩

theorem isPPP_indicator {k : ℕ} {S : Set (Fin k → ℤ)} (hS : IsPoly S) :
    IsPPP (fun y => by classical exact if y ∈ S then (1 : ℚ) else 0) := by
  classical
  obtain ⟨L, hdisj, rfl⟩ := isDisjPoly_of_isPoly hS
  clear hS
  refine ⟨L.map (fun B => (B, (1 : ℚ), (0 : Fin k → ℕ))), fun y => ?_⟩
  induction L with
  | nil => simp [polyUnion, evalPPP]
  | cons B tl ih =>
    rw [List.pairwise_cons] at hdisj
    have htl := ih hdisj.2
    dsimp only at htl ⊢
    simp only [polyUnion_cons, Set.mem_union, List.map_cons, evalPPP, List.sum_cons]
    change (if y ∈ B.toSet ∨ y ∈ polyUnion tl then (1 : ℚ) else 0) =
      evalPPPItem (B, 1, 0) y + evalPPP (tl.map fun B' => (B', (1 : ℚ), (0 : Fin k → ℕ))) y
    rw [← htl]
    simp only [evalPPPItem, evalMon, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    by_cases hB : y ∈ B.toSet
    · have hnot_tl : y ∉ polyUnion tl := by
        rintro ⟨B', hB', hyB'⟩
        exact Set.disjoint_left.mp (hdisj.1 B' hB') hB hyB'
      simp [hB, hnot_tl]
    · simp [hB]

-- First-maximum partition of a non-empty Fin-indexed family of AffForms
def maxIdxPoly {k p : ℕ} (A : Fin p → AffForm k) (i : Fin p) : BasicPoly k :=
  ⟨List.ofFn fun j : Fin p =>
    if j < i then affSub (affSub (A i) (A j)) (affConst k 1) else affSub (A i) (A j), []⟩

theorem mem_maxIdxPoly {k p : ℕ} (A : Fin p → AffForm k) (i : Fin p) (y : Fin k → ℤ) :
    y ∈ (maxIdxPoly A i).toSet ↔
      ∀ j : Fin p,
        (if j < i then evalAff (A j) y + 1 ≤ evalAff (A i) y else evalAff (A j) y ≤ evalAff (A i) y) := by
  simp only [maxIdxPoly, BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_ofFn,
    List.not_mem_nil, IsEmpty.forall_iff, imp_true_iff, and_true]
  constructor
  · intro hi j
    have h := hi _ ⟨j, rfl⟩
    split_ifs at h ⊢
    · rw [evalAff_sub, evalAff_sub, evalAff_const] at h; omega
    · rw [evalAff_sub] at h; omega
  · rintro hall _ ⟨j, rfl⟩
    have h := hall j
    split_ifs at h ⊢
    · rw [evalAff_sub, evalAff_sub, evalAff_const]; omega
    · rw [evalAff_sub]; omega

theorem disjoint_maxIdxPoly {k p : ℕ} (A : Fin p → AffForm k) {i₁ i₂ : Fin p} (hne : i₁ ≠ i₂) :
    Disjoint (maxIdxPoly A i₁).toSet (maxIdxPoly A i₂).toSet := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_maxIdxPoly] at hy₁ hy₂
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have h1 := hy₁ i₂
    have h2 := hy₂ i₁
    rw [if_neg (not_lt.mpr hlt.le)] at h1
    rw [if_pos hlt] at h2
    omega
  · exact hne rfl
  · have h1 := hy₁ i₂
    have h2 := hy₂ i₁
    rw [if_pos hgt] at h1
    rw [if_neg (not_lt.mpr hgt.le)] at h2
    omega

theorem exists_unique_maxIdxPoly {k p : ℕ} (hp : 0 < p) (A : Fin p → AffForm k) (y : Fin k → ℤ) :
    ∃ i : Fin p, y ∈ (maxIdxPoly A i).toSet := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ (fun i => evalAff (A i) y)
    Finset.univ_nonempty
  let Smax : Finset (Fin p) := Finset.univ.filter (fun i => ∀ j : Fin p, evalAff (A j) y ≤ evalAff (A i) y)
  have hSmax_ne : Smax.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hm₀ j (Finset.mem_univ j)⟩⟩
  let i₀ : Fin p := Smax.min' hSmax_ne
  refine ⟨i₀, (mem_maxIdxPoly A i₀ y).mpr fun j => ?_⟩
  have hi₀_max : ∀ j' : Fin p, evalAff (A j') y ≤ evalAff (A i₀) y :=
    (Finset.mem_filter.mp (Finset.min'_mem Smax hSmax_ne)).2
  split_ifs with hlt
  · have hle := hi₀_max j
    by_contra h_eq_gt
    have heq : evalAff (A j) y = evalAff (A i₀) y := by omega
    have hj_mem : j ∈ Smax := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' => by rw [heq]; exact hi₀_max j'⟩
    have hmin_le : i₀ ≤ j := Finset.min'_le Smax j hj_mem
    exact not_le.mpr hlt hmin_le
  · exact hi₀_max j

-- Eliminating the last variable from a single PPP item
theorem isPPP_sum_item_last {k : ℕ} (item : BasicPoly (k + 1) × ℚ × (Fin (k + 1) → ℕ))
    (N_form : AffForm k) :
    IsPPP (fun y : Fin k → ℤ =>
      ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
        evalPPPItem item (Fin.snoc (α := fun _ => ℤ) y z)) := by
  classical
  rcases item with ⟨B, c₀, e₀⟩
  let f_ge0 : AffForm (k + 1) := affVar (Fin.last k)
  let f_leN : AffForm (k + 1) := (Fin.snoc (α := fun _ => ℤ) N_form.1 (-1), N_form.2)
  let B₁ : BasicPoly (k + 1) := ⟨f_ge0 :: f_leN :: B.ineqs, B.congs⟩
  have hB₁_mem : ∀ (y : Fin k → ℤ) (z : ℤ),
      Fin.snoc (α := fun _ => ℤ) y z ∈ B₁.toSet ↔
        0 ≤ z ∧ z ≤ evalAff N_form y ∧ Fin.snoc (α := fun _ => ℤ) y z ∈ B.toSet := by
    intro y z
    simp only [B₁, BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    have h1 : evalAff f_ge0 (Fin.snoc (α := fun _ => ℤ) y z) = z := by
      rw [evalAff_var, Fin.snoc_last]
    have h2 : evalAff f_leN (Fin.snoc (α := fun _ => ℤ) y z) = evalAff N_form y - z := by
      rw [evalAff_snoc]
      simp only [f_leN, Fin.snoc_last]
      have hcast : (Fin.snoc (α := fun _ => ℤ) N_form.1 (-1)) ∘ Fin.castSucc = N_form.1 := by
        ext i; simp
      rw [hcast]
      ring
    rw [h1, h2]
    exact ⟨fun ⟨⟨ha, hb, hc⟩, hd⟩ => ⟨ha, by omega, hc, hd⟩,
      fun ⟨ha, hb, hc, hd⟩ => ⟨⟨ha, by omega, hc⟩, hd⟩⟩
  set N := normalizeBasicLast B₁
  let L : ℕ := scaleLast B₁
  have hL : 0 < L := scaleLast_pos B₁
  let p : ℕ := N.low.length
  let q : ℕ := N.up.length
  have hzero_in_low : ∃ A₀ ∈ N.low, ∀ y : Fin k → ℤ, evalAff A₀ y = 0 := by
    let q0 : ℕ := L / (f_ge0.1 (Fin.last k)).natAbs
    refine ⟨affScale (-(q0 : ℤ)) (f_ge0.1 ∘ Fin.castSucc, f_ge0.2), ?_, fun y => ?_⟩
    · simp only [N, normalizeBasicLast, List.mem_map, List.mem_filter]
      refine ⟨f_ge0, ⟨⟨List.mem_cons_self, ?_⟩, ?_⟩, rfl⟩
      · simp [f_ge0, affVar]
      · simp [f_ge0, affVar]
    · rw [evalAff_scale]
      have hcast0 : (f_ge0.1 ∘ Fin.castSucc, f_ge0.2) = affConst k 0 := by
        apply Prod.ext
        · ext i; simp [f_ge0, affVar, affConst]
        · rfl
      rw [hcast0, evalAff_const, mul_zero]
  have hp : 0 < p := by
    obtain ⟨A₀, hA₀, _⟩ := hzero_in_low
    exact List.length_pos_of_mem hA₀
  have hup_mem : ∃ U₀ ∈ N.up, ∀ y : Fin k → ℤ, evalAff U₀ y = (L : ℤ) * evalAff N_form y := by
    let q0 : ℕ := L / (f_leN.1 (Fin.last k)).natAbs
    refine ⟨affScale (q0 : ℤ) (f_leN.1 ∘ Fin.castSucc, f_leN.2), ?_, fun y => ?_⟩
    · simp only [N, normalizeBasicLast, List.mem_map, List.mem_filter]
      refine ⟨f_leN, ⟨⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩, ?_⟩, rfl⟩
      · simp [f_leN]
      · simp [f_leN]
    · rw [evalAff_scale]
      have hcastN : (f_leN.1 ∘ Fin.castSucc, f_leN.2) = N_form := by
        apply Prod.ext
        · ext i; simp [f_leN]
        · rfl
      have hq0 : q0 = L := by
        simp [q0, f_leN]
      rw [hcastN, hq0]
  have hq : 0 < q := by
    obtain ⟨U₀, hU₀, _⟩ := hup_mem
    exact List.length_pos_of_mem hU₀
  let lowFn : Fin p → AffForm k := fun i => N.low.get i
  let upFn : Fin q → AffForm k := fun j => N.up.get j
  let negUpFn : Fin q → AffForm k := fun j => affScale (-1) (upFn j)
  let M : ℕ := (N.cg.map (fun c => c.1 + 1)).prod
  have hM : 0 < M := by
    apply List.prod_pos
    intro m hm
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.succ_pos _
  have hM_int : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hdvdM : ∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ (M : ℤ) := by
    intro c hcm
    exact_mod_cast List.dvd_prod (List.mem_map.mpr ⟨c, hcm, rfl⟩)
  let d : ℕ := e₀ (Fin.last k)
  let H_poly : Fin M → Polynomial ℚ := fun r₀ =>
    Classical.choose (exists_prog_power_sum M r₀.1 d)
  have hH_poly : ∀ (r₀ : Fin M) (K : ℕ),
      ∑ idx ∈ Finset.range K, ((M : ℚ) * (idx : ℚ) + (r₀.1 : ℚ)) ^ d =
        (H_poly r₀).eval (K : ℚ) :=
    fun r₀ => Classical.choose_spec (exists_prog_power_sum M r₀.1 d)
  let Idx := Fin p × Fin q × Fin M × Fin M × Fin M
  let piecePoly : Idx → BasicPoly k := fun ⟨i, j, s, t, r₀⟩ =>
    N.base.inter <|
    (maxIdxPoly lowFn i).inter <|
    (maxIdxPoly negUpFn j).inter <|
    ⟨[affSub (upFn j) (lowFn i)],
     (M - 1, affSub (lowFn i) (affConst k (s.1 : ℤ))) ::
     (M - 1, affSub (upFn j) (affConst k (t.1 : ℤ))) ::
     (N.cg.map fun c => (c.1, affAdd (affConst k (r₀.1 : ℤ)) c.2))⟩
  let pieceMonSum : Idx → MonSum k := fun ⟨i, j, s, t, r₀⟩ =>
    let δ_lo : ℚ := if r₀.1 < s.1 then 1 else 0
    let δ_hi : ℚ := if t.1 < r₀.1 then 1 else 0
    let P_lo : MonSum k := affRatMonSum ((M : ℚ)⁻¹) (lowFn i) (-((s.1 : ℚ) * (M : ℚ)⁻¹) + δ_lo)
    let P_hi : MonSum k := affRatMonSum ((M : ℚ)⁻¹) (upFn j) (-((t.1 : ℚ) * (M : ℚ)⁻¹) + 1 - δ_hi)
    let diffP : MonSum k :=
      monSumSub (compPolyMonSum (H_poly r₀) P_hi) (compPolyMonSum (H_poly r₀) P_lo)
    monSumMul [(c₀ * ((L : ℚ) ^ d)⁻¹, e₀ ∘ Fin.castSucc)] diffP
  have hSumEq : ∀ y : Fin k → ℤ,
      ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
        evalPPPItem (B, c₀, e₀) (Fin.snoc (α := fun _ => ℤ) y z) =
      ∑ idx : Idx,
        (if y ∈ (piecePoly idx).toSet then evalMonSum (pieceMonSum idx) y else 0) := by
    intro y
    obtain ⟨i₀, hi₀⟩ := exists_unique_maxIdxPoly hp lowFn y
    obtain ⟨j₀, hj₀⟩ := exists_unique_maxIdxPoly hq negUpFn y
    have hlow_max : ∀ A ∈ N.low, evalAff A y ≤ evalAff (lowFn i₀) y := by
      intro A hA
      obtain ⟨idxA, rfl⟩ := List.mem_iff_get.mp hA
      have h := (mem_maxIdxPoly lowFn i₀ y).mp hi₀ idxA
      split_ifs at h <;> linarith
    have hlow_nonneg : 0 ≤ evalAff (lowFn i₀) y := by
      obtain ⟨A₀, hA₀, hA₀_zero⟩ := hzero_in_low
      have h := hlow_max A₀ hA₀
      rw [hA₀_zero y] at h
      exact h
    have hup_min : ∀ U ∈ N.up, evalAff (upFn j₀) y ≤ evalAff U y := by
      intro U hU
      obtain ⟨idxU, rfl⟩ := List.mem_iff_get.mp hU
      have h := (mem_maxIdxPoly negUpFn j₀ y).mp hj₀ idxU
      simp only [negUpFn, evalAff_scale] at h
      split_ifs at h <;> linarith
    have hLHS_scaled : ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
          evalPPPItem (B, c₀, e₀) (Fin.snoc (α := fun _ => ℤ) y z) =
        ∑ z' ∈ (Finset.Icc (evalAff (lowFn i₀) y) (evalAff (upFn j₀) y)).filter
            (fun z' => N.holds y z'),
          (c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc) * (z' : ℚ) ^ d := by
      have hfilter : ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
            evalPPPItem (B, c₀, e₀) (Fin.snoc (α := fun _ => ℤ) y z) =
          ∑ z ∈ (Finset.Icc (0 : ℤ) (evalAff N_form y)).filter
              (fun z => Fin.snoc (α := fun _ => ℤ) y z ∈ B₁.toSet),
            evalMon (c₀, e₀) (Fin.snoc (α := fun _ => ℤ) y z) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [Finset.mem_Icc] at hz
        simp only [evalPPPItem, hB₁_mem, hz.1, hz.2, true_and]
      rw [hfilter]
      refine Finset.sum_bij (fun z _ => (L : ℤ) * z) ?_ ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter, Finset.mem_Icc] at hz
        have hholds : N.holds y ((L : ℤ) * z) := (normalizeBasicLast_iff B₁ y z).mp hz.2
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hholds.2.1 (lowFn i₀) (List.get_mem _ _),
          hholds.2.2.1 (upFn j₀) (List.get_mem _ _)⟩, hholds⟩
      · intro z₁ _ z₂ _ heq
        exact mul_left_cancel₀ (by exact_mod_cast hL.ne') heq
      · intro z' hz'
        rw [Finset.mem_filter] at hz'
        have hdvdL : (L : ℤ) ∣ z' := by
          have hc := hz'.2.2.2.2 (L - 1, affConst k 0) List.mem_cons_self
          rwa [Nat.sub_add_cancel hL, evalAff_const, add_zero] at hc
        obtain ⟨z, rfl⟩ := hdvdL
        have hB₁_z : Fin.snoc (α := fun _ => ℤ) y z ∈ B₁.toSet :=
          (normalizeBasicLast_iff B₁ y z).mpr hz'.2
        have hbounds := (hB₁_mem y z).mp hB₁_z
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbounds.1, hbounds.2.1⟩, hB₁_z⟩, rfl⟩
      · intro z _
        simp only [evalMon, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        have hL_ne : (L : ℚ) ≠ 0 := by positivity
        have hcast_pow : (((L : ℤ) * z : ℤ) : ℚ) ^ d = (L : ℚ) ^ d * (z : ℚ) ^ d := by
          push_cast; exact mul_pow (L : ℚ) (z : ℚ) d
        rw [hcast_pow]
        have hd_eq : e₀ (Fin.last k) = d := rfl
        rw [hd_eq]
        calc c₀ * ((∏ x : Fin k, (y x : ℚ) ^ e₀ x.castSucc) * (z : ℚ) ^ d)
          _ = c₀ * (((L : ℚ) ^ d)⁻¹ * (L : ℚ) ^ d) *
                (∏ x : Fin k, (y x : ℚ) ^ e₀ x.castSucc) * (z : ℚ) ^ d := by
            rw [inv_mul_cancel₀ (pow_ne_zero d hL_ne), mul_one]; ring
          _ = (c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc) *
                ((L : ℚ) ^ d * (z : ℚ) ^ d) := by ring
    rw [hLHS_scaled]
    let rem_s : ℤ := evalAff (lowFn i₀) y % (M : ℤ)
    have hrem_s0 : 0 ≤ rem_s := Int.emod_nonneg _ hM_int.ne'
    have hrem_s1 : rem_s < (M : ℤ) := Int.emod_lt_of_pos _ hM_int
    let s₀ : Fin M := ⟨rem_s.toNat, by omega⟩
    let rem_t : ℤ := evalAff (upFn j₀) y % (M : ℤ)
    have hrem_t0 : 0 ≤ rem_t := Int.emod_nonneg _ hM_int.ne'
    have hrem_t1 : rem_t < (M : ℤ) := Int.emod_lt_of_pos _ hM_int
    let t₀ : Fin M := ⟨rem_t.toNat, by omega⟩
    have hs₀_dvd : (M : ℤ) ∣ evalAff (lowFn i₀) y - (s₀.1 : ℤ) := by
      have heq : (s₀.1 : ℤ) = rem_s := Int.toNat_of_nonneg hrem_s0
      rw [heq]
      exact dvd_sub_emod _ _
    have ht₀_dvd : (M : ℤ) ∣ evalAff (upFn j₀) y - (t₀.1 : ℤ) := by
      have heq : (t₀.1 : ℤ) = rem_t := Int.toNat_of_nonneg hrem_t0
      rw [heq]
      exact dvd_sub_emod _ _
    have hRHS_collapse : ∑ idx : Idx,
          (if y ∈ (piecePoly idx).toSet then evalMonSum (pieceMonSum idx) y else 0) =
        ∑ r₀ : Fin M,
          if y ∈ (piecePoly (i₀, j₀, s₀, t₀, r₀)).toSet then
            evalMonSum (pieceMonSum (i₀, j₀, s₀, t₀, r₀)) y
          else 0 := by
      dsimp only [Idx]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single s₀]
          · rw [Finset.sum_eq_single t₀]
            · intro t _ ht_ne
              apply Finset.sum_eq_zero; intro r₀ _
              rw [if_neg]; intro hy_mem
              simp only [piecePoly, BasicPoly.toSet_inter, Set.mem_inter_iff] at hy_mem
              have hc := hy_mem.2.2.2.2 (M - 1, affSub (upFn j₀) (affConst k (t.1 : ℤ)))
                (by simp)
              dsimp only at hc
              rw [Nat.sub_add_cancel hM, evalAff_sub, evalAff_const] at hc
              have hdiff := dvd_sub ht₀_dvd hc
              have heq : (evalAff (upFn j₀) y - (t₀.1 : ℤ)) - (evalAff (upFn j₀) y - (t.1 : ℤ)) =
                  (t.1 : ℤ) - (t₀.1 : ℤ) := by ring
              rw [heq] at hdiff
              rcases lt_trichotomy t.1 t₀.1 with hlt | heq_val | hgt
              · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdiff); omega
              · exact ht_ne (Fin.ext heq_val)
              · have := Int.le_of_dvd (by omega) hdiff; omega
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro s _ hs_ne
            apply Finset.sum_eq_zero; intro t _
            apply Finset.sum_eq_zero; intro r₀ _
            rw [if_neg]; intro hy_mem
            simp only [piecePoly, BasicPoly.toSet_inter, Set.mem_inter_iff] at hy_mem
            have hc := hy_mem.2.2.2.2 (M - 1, affSub (lowFn i₀) (affConst k (s.1 : ℤ)))
              (by simp)
            dsimp only at hc
            rw [Nat.sub_add_cancel hM, evalAff_sub, evalAff_const] at hc
            have hdiff := dvd_sub hs₀_dvd hc
            have heq : (evalAff (lowFn i₀) y - (s₀.1 : ℤ)) - (evalAff (lowFn i₀) y - (s.1 : ℤ)) =
                (s.1 : ℤ) - (s₀.1 : ℤ) := by ring
            rw [heq] at hdiff
            rcases lt_trichotomy s.1 s₀.1 with hlt | heq_val | hgt
            · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdiff); omega
            · exact hs_ne (Fin.ext heq_val)
            · have := Int.le_of_dvd (by omega) hdiff; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj_ne
          apply Finset.sum_eq_zero; intro s _
          apply Finset.sum_eq_zero; intro t _
          apply Finset.sum_eq_zero; intro r₀ _
          rw [if_neg]; intro hy_mem
          simp only [piecePoly, BasicPoly.toSet_inter, Set.mem_inter_iff] at hy_mem
          exact Set.disjoint_left.mp (disjoint_maxIdxPoly negUpFn hj_ne.symm) hj₀ hy_mem.2.2.1
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi_ne
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro t _
        apply Finset.sum_eq_zero; intro r₀ _
        rw [if_neg]; intro hy_mem
        simp only [piecePoly, BasicPoly.toSet_inter, Set.mem_inter_iff] at hy_mem
        exact Set.disjoint_left.mp (disjoint_maxIdxPoly lowFn hi_ne.symm) hi₀ hy_mem.2.1
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hRHS_collapse]
    by_cases hvalid : y ∈ N.base.toSet ∧ evalAff (lowFn i₀) y ≤ evalAff (upFn j₀) y
    · rcases hvalid with ⟨hy_base, hlu_le⟩
      have hLHS_part : ∑ z' ∈ (Finset.Icc (evalAff (lowFn i₀) y) (evalAff (upFn j₀) y)).filter
            (fun z' => N.holds y z'),
          (c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc) * (z' : ℚ) ^ d =
          ∑ r₀ : Fin M,
            if ∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ (r₀.1 : ℤ) + evalAff c.2 y then
              ∑ z' ∈ (Finset.Icc (evalAff (lowFn i₀) y) (evalAff (upFn j₀) y)).filter
                  (fun z' => (M : ℤ) ∣ z' - (r₀.1 : ℤ)),
                (c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc) * (z' : ℚ) ^ d
            else 0 := by
        trans ∑ r₀ : Fin M,
          ∑ z' ∈ ((Finset.Icc (evalAff (lowFn i₀) y) (evalAff (upFn j₀) y)).filter
              (fun z' => N.holds y z')).filter (fun z' => (M : ℤ) ∣ z' - (r₀.1 : ℤ)),
            (c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc) * (z' : ℚ) ^ d
        · rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z'
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            refine ⟨fun hz' => ?_, fun ⟨_, hz', _⟩ => hz'⟩
            let rem := z' % (M : ℤ)
            have h0 : 0 ≤ rem := Int.emod_nonneg z' hM_int.ne'
            have h1 : rem < (M : ℤ) := Int.emod_lt_of_pos z' hM_int
            refine ⟨⟨rem.toNat, by omega⟩, hz', ?_⟩
            dsimp only
            rw [Int.toNat_of_nonneg h0]
            exact dvd_sub_emod z' (M : ℤ)
          · intro r₁ _ r₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro z' hz₁ hz₂
            rw [Finset.mem_filter] at hz₁ hz₂
            have hsub := dvd_sub hz₁.2 hz₂.2
            have heq : (z' - (r₁.1 : ℤ)) - (z' - (r₂.1 : ℤ)) = (r₂.1 : ℤ) - (r₁.1 : ℤ) := by ring
            rw [heq] at hsub
            rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq_v | hgt
            · have := Int.le_of_dvd (by omega) hsub; omega
            · exact hne (Fin.ext heq_v)
            · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hsub); omega
        · refine Finset.sum_congr rfl fun r₀ _ => ?_
          by_cases hcg_r : ∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ (r₀.1 : ℤ) + evalAff c.2 y
          · rw [if_pos hcg_r]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z'
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨fun ⟨⟨hbnd, _⟩, hmod⟩ => ⟨hbnd, hmod⟩, fun ⟨hbnd, hmod⟩ => ⟨⟨hbnd, ?_⟩, hmod⟩⟩
            refine ⟨hy_base, fun A hA => (hlow_max A hA).trans hbnd.1,
              fun U hU => hbnd.2.trans (hup_min U hU), fun c hcm => ?_⟩
            have hd1 : ((c.1 + 1 : ℕ) : ℤ) ∣ z' - (r₀.1 : ℤ) := dvd_trans (hdvdM c hcm) hmod
            have hsum_dvd := dvd_add hd1 (hcg_r c hcm)
            have heq : (z' - (r₀.1 : ℤ)) + ((r₀.1 : ℤ) + evalAff c.2 y) = z' + evalAff c.2 y := by ring
            rwa [heq] at hsum_dvd
          · rw [if_neg hcg_r]
            apply Finset.sum_eq_zero
            intro z' hz'
            exfalso; apply hcg_r
            rw [Finset.mem_filter, Finset.mem_filter] at hz'
            intro c hcm
            have hd1 : ((c.1 + 1 : ℕ) : ℤ) ∣ z' - (r₀.1 : ℤ) := dvd_trans (hdvdM c hcm) hz'.2
            have hsub := dvd_sub (hz'.1.2.2.2.2 c hcm) hd1
            have heq : (z' + evalAff c.2 y) - (z' - (r₀.1 : ℤ)) = (r₀.1 : ℤ) + evalAff c.2 y := by ring
            rwa [heq] at hsub
      rw [hLHS_part]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      have hmem_iff : y ∈ (piecePoly (i₀, j₀, s₀, t₀, r₀)).toSet ↔
          ∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ (r₀.1 : ℤ) + evalAff c.2 y := by
        rw [BasicPoly.toSet_inter, Set.mem_inter_iff, BasicPoly.toSet_inter, Set.mem_inter_iff,
          BasicPoly.toSet_inter, Set.mem_inter_iff]
        constructor
        · rintro ⟨-, -, -, htail⟩ c hcm
          have h := htail.2 (c.1, affAdd (affConst k (r₀.1 : ℤ)) c.2)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hcm, rfl⟩)))
          dsimp only at h
          rwa [evalAff_add, evalAff_const] at h
        · intro hcg_r
          refine ⟨hy_base, hi₀, hj₀, ?_, ?_⟩
          · intro f hf
            rw [List.mem_singleton] at hf; rw [hf, evalAff_sub]; linarith
          · intro c' hc'
            simp only [List.mem_cons, List.mem_map] at hc'
            rcases hc' with rfl | rfl | ⟨c, hcm, rfl⟩
            · dsimp only; rw [Nat.sub_add_cancel hM, evalAff_sub, evalAff_const]; exact hs₀_dvd
            · dsimp only; rw [Nat.sub_add_cancel hM, evalAff_sub, evalAff_const]; exact ht₀_dvd
            · dsimp only; rw [evalAff_add, evalAff_const]; exact hcg_r c hcm
      by_cases hcg_r : ∀ c ∈ N.cg, ((c.1 + 1 : ℕ) : ℤ) ∣ (r₀.1 : ℤ) + evalAff c.2 y
      · rw [if_pos hcg_r, if_pos (hmem_iff.mpr hcg_r)]
        have hprog := sum_Icc_mod_eq hM s₀.2 t₀.2 r₀.2 hlow_nonneg hlu_le hs₀_dvd ht₀_dvd
          (fun z' => (z' : ℚ) ^ d)
        rcases hprog with ⟨ha_lo_0, _, hsum_prog⟩
        rw [← Finset.mul_sum, hsum_prog]
        set q₁ : ℤ := (evalAff (lowFn i₀) y - (s₀.1 : ℤ)) / (M : ℤ)
        set q₂ : ℤ := (evalAff (upFn j₀) y - (t₀.1 : ℤ)) / (M : ℤ)
        set δ_lo_z : ℤ := if r₀.1 < s₀.1 then 1 else 0
        set δ_hi_z : ℤ := if t₀.1 < r₀.1 then 1 else 0
        set a_lo : ℤ := q₁ + δ_lo_z
        set a_hi : ℤ := q₂ + 1 - δ_hi_z
        have ha_hi_0 : 0 ≤ a_hi := by
          have := sum_Icc_mod_eq hM s₀.2 t₀.2 r₀.2 hlow_nonneg hlu_le hs₀_dvd ht₀_dvd (fun _ => 0)
          exact le_trans this.1 this.2.1
        have hcast_pow : ∀ K : ℕ,
            ∑ q_idx ∈ Finset.range K, (((M : ℤ) * (q_idx : ℤ) + (r₀.1 : ℤ) : ℤ) : ℚ) ^ d =
              (H_poly r₀).eval (K : ℚ) := by
          intro K
          rw [← hH_poly r₀ K]
          refine Finset.sum_congr rfl fun q_idx _ => ?_
          push_cast; rfl
        rw [hcast_pow a_hi.toNat, hcast_pow a_lo.toNat]
        simp only [pieceMonSum, evalMonSum_mul, evalMonSum_sub, evalMonSum_compPoly]
        have hlead : evalMonSum [(c₀ * ((L : ℚ) ^ d)⁻¹, e₀ ∘ Fin.castSucc)] y =
            c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc := by
          simp [evalMonSum, evalMon]
        rw [hlead]
        congr 2
        · congr 1
          rw [evalMonSum_affRat]
          have htoNat : (a_hi.toNat : ℚ) = (a_hi : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg ha_hi_0
          rw [htoNat]
          have hq₂_mul : (M : ℤ) * q₂ = evalAff (upFn j₀) y - (t₀.1 : ℤ) :=
            Int.mul_ediv_cancel' ht₀_dvd
          have hq₂_rat : (q₂ : ℚ) = (M : ℚ)⁻¹ * ((evalAff (upFn j₀) y : ℚ) - (t₀.1 : ℚ)) := by
            have hM_ne : (M : ℚ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hM_ne
            rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
            exact_mod_cast hq₂_mul
          have hδ : ((δ_hi_z : ℤ) : ℚ) = if t₀.1 < r₀.1 then (1 : ℚ) else 0 := by
            dsimp [δ_hi_z]; split_ifs <;> simp
          dsimp [a_hi]
          push_cast
          rw [hq₂_rat, hδ]
          ring
        · congr 1
          rw [evalMonSum_affRat]
          have htoNat : (a_lo.toNat : ℚ) = (a_lo : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg ha_lo_0
          rw [htoNat]
          have hq₁_mul : (M : ℤ) * q₁ = evalAff (lowFn i₀) y - (s₀.1 : ℤ) :=
            Int.mul_ediv_cancel' hs₀_dvd
          have hq₁_rat : (q₁ : ℚ) = (M : ℚ)⁻¹ * ((evalAff (lowFn i₀) y : ℚ) - (s₀.1 : ℚ)) := by
            have hM_ne : (M : ℚ) ≠ 0 := by positivity
            apply mul_left_cancel₀ hM_ne
            rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
            exact_mod_cast hq₁_mul
          have hδ : ((δ_lo_z : ℤ) : ℚ) = if r₀.1 < s₀.1 then (1 : ℚ) else 0 := by
            dsimp [δ_lo_z]; split_ifs <;> simp
          dsimp [a_lo]
          push_cast
          rw [hq₁_rat, hδ]
          ring
      · rw [if_neg hcg_r, if_neg (mt hmem_iff.mp hcg_r)]
    · have hLHS0 : ∑ z' ∈ (Finset.Icc (evalAff (lowFn i₀) y) (evalAff (upFn j₀) y)).filter
            (fun z' => N.holds y z'),
          (c₀ * ((L : ℚ) ^ d)⁻¹ * ∏ m : Fin k, (y m : ℚ) ^ e₀ m.castSucc) * (z' : ℚ) ^ d = 0 := by
        apply Finset.sum_eq_zero
        intro z' hz'
        exfalso; apply hvalid
        rw [Finset.mem_filter, Finset.mem_Icc] at hz'
        exact ⟨hz'.2.1, hz'.1.1.trans hz'.1.2⟩
      have hRHS0 : (∑ r₀ : Fin M,
          if y ∈ (piecePoly (i₀, j₀, s₀, t₀, r₀)).toSet then
            evalMonSum (pieceMonSum (i₀, j₀, s₀, t₀, r₀)) y
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r₀ _
        rw [if_neg]; intro hy_mem
        apply hvalid
        simp only [piecePoly, BasicPoly.toSet_inter, Set.mem_inter_iff] at hy_mem
        have hlu := hy_mem.2.2.2.1 (affSub (upFn j₀) (lowFn i₀)) (by simp)
        rw [evalAff_sub] at hlu
        exact ⟨hy_mem.1, by linarith⟩
      rw [hLHS0, hRHS0]
  have hFinal : IsPPP (fun y : Fin k → ℤ => ∑ idx : Idx,
      if y ∈ (piecePoly idx).toSet then evalMonSum (pieceMonSum idx) y else 0) :=
    isPPP_finsetSum Finset.univ _ fun idx _ => isPPP_monSumOnBasic (piecePoly idx) (pieceMonSum idx)
  obtain ⟨L_out, hL_out⟩ := hFinal
  exact ⟨L_out, fun y => (hSumEq y).trans (hL_out y)⟩

theorem isPPP_sum_list_last {k : ℕ} (L : PPP (k + 1)) (N_form : AffForm k) :
    IsPPP (fun y : Fin k → ℤ =>
      ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
        evalPPP L (Fin.snoc (α := fun _ => ℤ) y z)) := by
  induction L with
  | nil => simpa [evalPPP] using isPPP_zero k
  | cons item tl ih =>
    have hsplit : (fun y : Fin k → ℤ =>
          ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
            evalPPP (item :: tl) (Fin.snoc (α := fun _ => ℤ) y z)) =
        (fun y : Fin k → ℤ =>
          (∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
            evalPPPItem item (Fin.snoc (α := fun _ => ℤ) y z)) +
          (∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
            evalPPP tl (Fin.snoc (α := fun _ => ℤ) y z))) := by
      ext y
      simp only [evalPPP, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [hsplit]
    exact isPPP_add (isPPP_sum_item_last item N_form) ih

theorem isPPP_sum_last {k : ℕ} {F : (Fin (k + 1) → ℤ) → ℚ} (hF : IsPPP F)
    (N_form : AffForm k) :
    IsPPP (fun y : Fin k → ℤ =>
      ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y), F (Fin.snoc (α := fun _ => ℤ) y z)) := by
  obtain ⟨L, hL⟩ := hF
  have hEq : (fun y : Fin k → ℤ =>
        ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y), F (Fin.snoc (α := fun _ => ℤ) y z)) =
      (fun y : Fin k → ℤ =>
        ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff N_form y),
          evalPPP L (Fin.snoc (α := fun _ => ℤ) y z)) := by
    ext y; exact Finset.sum_congr rfl fun z _ => hL _
  rw [hEq]
  exact isPPP_sum_list_last L N_form

-- 1D eventually periodic polynomial -> RationalSeries
theorem coeff_poly_sub_shift (Q : Polynomial ℚ) (M D : ℕ)
    (hdeg : ∀ j, D + 1 ≤ j → Q.coeff j = 0) :
    ∀ j, D ≤ j → (Q - Q.comp (Polynomial.X - Polynomial.C (M : ℚ))).coeff j = 0 := by
  have hQ_eq : Q = ∑ m ∈ Finset.range (D + 1), Polynomial.C (Q.coeff m) * Polynomial.X ^ m := by
    ext j
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · exact hdeg j (by omega)
  intro j hj
  rw [hQ_eq]
  have hlin : (∑ m ∈ Finset.range (D + 1), Polynomial.C (Q.coeff m) * Polynomial.X ^ m) -
      (∑ m ∈ Finset.range (D + 1), Polynomial.C (Q.coeff m) * Polynomial.X ^ m).comp
        (Polynomial.X - Polynomial.C (M : ℚ)) =
      ∑ m ∈ Finset.range (D + 1),
        Polynomial.C (Q.coeff m) *
          (Polynomial.X ^ m - (Polynomial.X - Polynomial.C (M : ℚ)) ^ m) := by
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hlin, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_range] at hm
  rw [Polynomial.coeff_C_mul]
  suffices h0 : (Polynomial.X ^ m - (Polynomial.X - Polynomial.C (M : ℚ)) ^ m).coeff j = 0 by
    rw [h0, mul_zero]
  by_cases hmD : m < D
  · rw [Polynomial.coeff_sub]
    have h1 : (Polynomial.X ^ m : Polynomial ℚ).coeff j = 0 := by
      rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    have h2 : ((Polynomial.X - Polynomial.C (M : ℚ)) ^ m).coeff j = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg1 : (Polynomial.X - Polynomial.C (M : ℚ)).natDegree ≤ 1 := by
        calc (Polynomial.X - Polynomial.C (M : ℚ)).natDegree
          _ ≤ max Polynomial.X.natDegree (Polynomial.C (M : ℚ)).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by simp
      calc ((Polynomial.X - Polynomial.C (M : ℚ)) ^ m).natDegree
        _ ≤ m * (Polynomial.X - Polynomial.C (M : ℚ)).natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 1 := Nat.mul_le_mul_left m hdeg1
        _ < j := by omega
    rw [h1, h2, sub_zero]
  · have hm_eq : m = D := by omega
    subst hm_eq
    have hexp : Polynomial.X ^ m - (Polynomial.X - Polynomial.C (M : ℚ)) ^ m =
        -(∑ r ∈ Finset.range m,
          Polynomial.X ^ r * (-Polynomial.C (M : ℚ)) ^ (m - r) *
            (Nat.choose m r : Polynomial ℚ)) := by
      have hpow := add_pow (Polynomial.X : Polynomial ℚ) (-Polynomial.C (M : ℚ)) m
      rw [Finset.sum_range_succ] at hpow
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hpow
      have hsub_eq : (Polynomial.X - Polynomial.C (M : ℚ)) ^ m =
          (Polynomial.X + -Polynomial.C (M : ℚ)) ^ m := by ring
      rw [hsub_eq, hpow]
      ring
    rw [hexp, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    suffices hs0 : ∑ r ∈ Finset.range m,
        (Polynomial.X ^ r * (-Polynomial.C (M : ℚ)) ^ (m - r) *
          (Nat.choose m r : Polynomial ℚ)).coeff j = 0 by
      rw [hs0, neg_zero]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_range] at hr
    have hconst : (-Polynomial.C (M : ℚ)) ^ (m - r) * (Nat.choose m r : Polynomial ℚ) =
        Polynomial.C ((-(M : ℚ)) ^ (m - r) * (Nat.choose m r : ℚ)) := by
      rw [← Polynomial.C_eq_natCast]
      simp [map_mul, map_pow, map_neg]
    rw [mul_assoc, hconst, mul_comm (Polynomial.X ^ r), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

theorem rationalSeries_eventually_periodic_poly :
    ∀ (D : ℕ) (g : ℕ → ℚ) (ind : ℕ → Prop) [DecidablePred ind] (N₀ M : ℕ),
      0 < M → (∀ n, N₀ ≤ n → (ind (n + M) ↔ ind n)) →
      ∀ (Q : Polynomial ℚ), (∀ j, D ≤ j → Q.coeff j = 0) →
        (∀ n, N₀ ≤ n → g n = if ind n then Q.eval (n : ℚ) else 0) →
        RationalSeries (PowerSeries.mk g) := by
  intro D
  induction D with
  | zero =>
    intro g ind _ N₀ _ _ _ Q hdeg hg
    have hQ0 : Q = 0 := by ext j; exact hdeg j (Nat.zero_le j)
    apply rationalSeries_mk_of_finite_support g N₀
    intro n hn
    rw [hg n hn.le, hQ0]
    simp
  | succ D ih =>
    intro g ind _ N₀ M hM hper Q hdeg hg
    have hr_ne : (1 - Polynomial.X ^ M : Polynomial ℚ) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      simp [zero_pow hM.ne'] at hev
    apply rationalSeries_of_polynomial_mul (1 - Polynomial.X ^ M) hr_ne
    let g' : ℕ → ℚ := fun k => if k < M then g k else g k - g (k - M)
    have hmul_eq : algebraMap (Polynomial ℚ) (PowerSeries ℚ) (1 - Polynomial.X ^ M) *
        PowerSeries.mk g = PowerSeries.mk g' := by
      ext k
      rw [map_sub, map_one, map_pow, algebraMap_X, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
      dsimp [g']
      by_cases hlt : k < M
      · rw [if_pos hlt, if_neg (by omega : ¬ M ≤ k), sub_zero]
      · rw [if_neg hlt, if_pos (by omega : M ≤ k), PowerSeries.coeff_mk]
    rw [hmul_eq]
    let ΔQ : Polynomial ℚ := Q - Q.comp (Polynomial.X - Polynomial.C (M : ℚ))
    apply ih g' ind (N₀ + M) M hM (fun n hn => hper n (by omega)) ΔQ
      (coeff_poly_sub_shift Q M D hdeg)
    intro k hk
    have hk_ge_M : ¬ k < M := by omega
    dsimp [g']
    rw [if_neg hk_ge_M]
    have hkM_ge : N₀ ≤ k - M := by omega
    have hk_ge : N₀ ≤ k := by omega
    have hind_eq : ind k ↔ ind (k - M) := by
      have h := hper (k - M) hkM_ge
      rwa [Nat.sub_add_cancel (by omega : M ≤ k)] at h
    rw [hg k hk_ge, hg (k - M) hkM_ge]
    by_cases hi : ind k
    · rw [if_pos hi, if_pos (hind_eq.mp hi), if_pos hi]
      simp only [ΔQ, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
      congr 2
      exact Nat.cast_sub (by omega)
    · rw [if_neg hi, if_neg (mt hind_eq.mpr hi), if_neg hi, sub_zero]

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b tl ih =>
    simp only [List.mem_cons, List.foldr_cons] at h ⊢
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem exists_periodic_basicPoly_one (B : BasicPoly 1) :
    ∃ N₀ M : ℕ, 0 < M ∧ ∀ n, N₀ ≤ n →
      ((fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) ∈ B.toSet ↔ (fun _ : Fin 1 => (n : ℤ)) ∈ B.toSet) := by
  let boundOf : AffForm 1 → ℕ := fun f => (|f.2| + 1).toNat
  let N₀ : ℕ := (B.ineqs.map boundOf).foldr max 0
  let M : ℕ := (B.congs.map (fun c => c.1 + 1)).prod
  have hM : 0 < M := by
    apply List.prod_pos
    intro m hm
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.succ_pos _
  refine ⟨N₀, M, hM, fun n hn => ?_⟩
  have hineq_iff : ∀ f ∈ B.ineqs,
      (0 ≤ evalAff f (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) ↔
       0 ≤ evalAff f (fun _ : Fin 1 => (n : ℤ))) := by
    intro f hf
    have hbound_le : boundOf f ≤ N₀ := le_foldr_max (List.mem_map.mpr ⟨f, hf, rfl⟩)
    have heval : ∀ m : ℕ, evalAff f (fun _ : Fin 1 => (m : ℤ)) = f.1 0 * (m : ℤ) + f.2 := by
      intro m; simp [evalAff]
    rw [heval, heval]
    have hn_bound : |f.2| + 1 ≤ (n : ℤ) := by
      dsimp [boundOf] at hbound_le
      have h0 : 0 ≤ |f.2| + 1 := by positivity
      omega
    rcases lt_trichotomy (f.1 0) 0 with hneg | hz0 | hpos
    · have h1 : f.1 0 * (n : ℤ) + f.2 < 0 := by
        have hle1 : f.1 0 * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
        have hle2 : f.2 ≤ |f.2| := le_abs_self f.2
        linarith
      have h2 : f.1 0 * ((n + M : ℕ) : ℤ) + f.2 < 0 := by
        have hnm : (n : ℤ) ≤ ((n + M : ℕ) : ℤ) := by omega
        have hle1 : f.1 0 * ((n + M : ℕ) : ℤ) ≤ f.1 0 * (n : ℤ) :=
          mul_le_mul_of_nonpos_left hnm hneg.le
        linarith
      omega
    · rw [hz0, zero_mul, zero_mul]
    · have h1 : 0 ≤ f.1 0 * (n : ℤ) + f.2 := by
        have hge1 : (n : ℤ) ≤ f.1 0 * (n : ℤ) := by nlinarith
        have hge2 : -|f.2| ≤ f.2 := neg_abs_le f.2
        linarith
      have h2 : 0 ≤ f.1 0 * ((n + M : ℕ) : ℤ) + f.2 := by
        have hnm : (n : ℤ) ≤ ((n + M : ℕ) : ℤ) := by omega
        have hge1 : f.1 0 * (n : ℤ) ≤ f.1 0 * ((n + M : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left hnm hpos.le
        linarith
      omega
  have hcong_iff : ∀ c ∈ B.congs,
      (((c.1 + 1 : ℕ) : ℤ) ∣ evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) ↔
       ((c.1 + 1 : ℕ) : ℤ) ∣ evalAff c.2 (fun _ : Fin 1 => (n : ℤ))) := by
    intro c hcm
    have hdvdM : ((c.1 + 1 : ℕ) : ℤ) ∣ (M : ℤ) := by
      exact_mod_cast List.dvd_prod (List.mem_map.mpr ⟨c, hcm, rfl⟩)
    have hdiff : evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) -
        evalAff c.2 (fun _ : Fin 1 => (n : ℤ)) = c.2.1 0 * (M : ℤ) := by
      simp only [evalAff, Fin.sum_univ_one, Nat.cast_add]
      ring
    have hdvd_diff : ((c.1 + 1 : ℕ) : ℤ) ∣
        evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) -
          evalAff c.2 (fun _ : Fin 1 => (n : ℤ)) := by
      rw [hdiff]
      exact dvd_mul_of_dvd_right hdvdM _
    constructor
    · intro h1
      have h2 := dvd_sub h1 hdvd_diff
      have heq : evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) -
          (evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) -
            evalAff c.2 (fun _ : Fin 1 => (n : ℤ))) =
          evalAff c.2 (fun _ : Fin 1 => (n : ℤ)) := by ring
      rwa [heq] at h2
    · intro h1
      have h2 := dvd_add h1 hdvd_diff
      have heq : evalAff c.2 (fun _ : Fin 1 => (n : ℤ)) +
          (evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) -
            evalAff c.2 (fun _ : Fin 1 => (n : ℤ))) =
          evalAff c.2 (fun _ : Fin 1 => ((n + M : ℕ) : ℤ)) := by ring
      rwa [heq] at h2
  simp only [BasicPoly.toSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hi, hc⟩ => ⟨fun f hf => (hineq_iff f hf).mp (hi f hf),
      fun c hcm => (hcong_iff c hcm).mp (hc c hcm)⟩,
    fun ⟨hi, hc⟩ => ⟨fun f hf => (hineq_iff f hf).mpr (hi f hf),
      fun c hcm => (hcong_iff c hcm).mpr (hc c hcm)⟩⟩

theorem rationalSeries_evalPPP_one (L : PPP 1) :
    RationalSeries (PowerSeries.mk fun n : ℕ => evalPPP L (fun _ => (n : ℤ))) := by
  classical
  induction L with
  | nil =>
    convert rationalSeries_zero
    ext n; simp [evalPPP]
  | cons item tl ih =>
    have hadd : (PowerSeries.mk fun n : ℕ => evalPPP (item :: tl) (fun _ => (n : ℤ))) =
        (PowerSeries.mk fun n : ℕ => evalPPPItem item (fun _ => (n : ℤ))) +
        (PowerSeries.mk fun n : ℕ => evalPPP tl (fun _ => (n : ℤ))) := by
      ext n; simp [evalPPP]
    rw [hadd]
    refine rationalSeries_add ?_ ih
    rcases item with ⟨B, c, e⟩
    obtain ⟨N₀, M, hM, hper⟩ := exists_periodic_basicPoly_one B
    let Q : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ (e 0)
    have hdeg : ∀ j, e 0 + 1 ≤ j → Q.coeff j = 0 := by
      intro j hj
      simp only [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), mul_zero]
    exact rationalSeries_eventually_periodic_poly (e 0 + 1) _
      (fun n => (fun _ : Fin 1 => (n : ℤ)) ∈ B.toSet) N₀ M hM hper Q hdeg
      (fun n _ => by simp [evalPPPItem, evalMon, Q])

theorem rationalSeries_of_isPPP_one {F : (Fin 1 → ℤ) → ℚ} (hF : IsPPP F) :
    RationalSeries (PowerSeries.mk fun n : ℕ => F (fun _ => (n : ℤ))) := by
  obtain ⟨L, hL⟩ := hF
  have hEq : (PowerSeries.mk fun n : ℕ => F (fun _ => (n : ℤ))) =
      PowerSeries.mk fun n : ℕ => evalPPP L (fun _ => (n : ℤ)) := by
    ext n; simp [hL]
  rw [hEq]
  exact rationalSeries_evalPPP_one L

-- Master Theorem P2: Counting bounded integer points of an IsPoly fiber
theorem isPPP_sum_vec :
    ∀ (m : ℕ) {F : (Fin (1 + m) → ℤ) → ℚ}, IsPPP F →
      IsPPP (fun y : Fin 1 → ℤ =>
        ∑ x ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (0 : ℤ) (y 0)),
          F (appendVec y x)) := by
  intro m
  induction m with
  | zero =>
    intro F hF
    obtain ⟨L, hL⟩ := hF
    refine ⟨L, fun y => ?_⟩
    dsimp only
    have huniv : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc (0 : ℤ) (y 0)) = {Fin.elim0} := by
      ext x; simp [eq_iff_true_of_subsingleton]
    rw [huniv, Finset.sum_singleton]
    exact hL y
  | succ m ih =>
    intro F hF
    let idx0 : Fin (1 + m) := Fin.castAdd m 0
    have hstep1 : IsPPP (fun w : Fin (1 + m) → ℤ =>
        ∑ z ∈ Finset.Icc (0 : ℤ) (evalAff (affVar idx0) w),
          F (Fin.snoc (α := fun _ => ℤ) w z)) :=
      isPPP_sum_last hF (affVar idx0)
    have hstep2 := ih hstep1
    obtain ⟨L, hL⟩ := hstep2
    refine ⟨L, fun y => ?_⟩
    rw [← hL y]
    dsimp only
    have hhead : ∀ x : Fin m → ℤ, evalAff (affVar idx0) (appendVec y x) = y 0 := fun x => by
      rw [evalAff_var]; exact appendVec_left y 0 x
    simp_rw [hhead]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij
      (fun p _ => Fin.snoc (α := fun _ => ℤ) p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro j
      induction j using Fin.lastCases with
      | last => simpa using hp.2
      | cast j₀ => simpa using hp.1 j₀
    · intro p₁ _ p₂ _ heq
      ext i
      · have h := congrFun heq i.castSucc
        simpa using h
      · have h := congrFun heq (Fin.last m)
        simpa using h
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      refine ⟨(x ∘ Fin.castSucc, x (Fin.last m)), ?_, ?_⟩
      · rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun j => hx j.castSucc, hx (Fin.last m)⟩
      · ext j
        induction j using Fin.lastCases with
        | last => simp
        | cast j₀ => simp
    · intro p _
      congr 1
      change Fin.snoc (α := fun _ => ℤ) (appendVec y p.1) p.2 =
        appendVec y (Fin.snoc (α := fun _ => ℤ) p.1 p.2)
      simp only [appendVec]
      have hcast : (Fin.snoc (α := fun _ => ℤ) p.1 p.2) ∘ Fin.castSucc = p.1 := by
        ext j; simp
      rw [hcast, Fin.snoc_last]

theorem rationalSeries_count_bounded_poly (m : ℕ) (S : Set (Fin (1 + m) → ℤ)) (hS : IsPoly S)
    (hbnd : ∀ (n : ℕ) (x : Fin m → ℕ),
      appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ S → ∀ i, x i ≤ n) :
    RationalSeries (PowerSeries.mk fun n : ℕ =>
      ((Set.ncard {x : Fin m → ℕ |
        appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ S} : ℕ) : ℚ)) := by
  classical
  have hInd := isPPP_indicator hS
  have hSum := isPPP_sum_vec m hInd
  have hRat := rationalSeries_of_isPPP_one hSum
  convert hRat using 1
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  let finSetNat : Finset (Fin m → ℕ) :=
    (Fintype.piFinset (fun _ : Fin m => Finset.range (n + 1))).filter
      (fun x => appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ S)
  have hSetEq : {x : Fin m → ℕ |
      appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ S} = (finSetNat : Set (Fin m → ℕ)) := by
    ext x
    simp only [finSetNat, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun hx => ⟨fun i => Nat.lt_succ_of_le (hbnd n x hx i), hx⟩, fun ⟨_, hx⟩ => hx⟩
  rw [hSetEq, Set.ncard_coe_finset]
  have hcard_sum : (finSetNat.card : ℚ) =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc (0 : ℤ) (n : ℤ)),
        if appendVec (fun _ : Fin 1 => (n : ℤ)) z ∈ S then (1 : ℚ) else 0 := by
    rw [← Finset.sum_filter]
    have hones : (finSetNat.card : ℚ) = ∑ _ ∈ finSetNat, (1 : ℚ) := by simp
    rw [hones]
    refine Finset.sum_bij (fun x _ => fun i => (x i : ℤ)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [finSetNat, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun i => ⟨Nat.cast_nonneg _, by have := hx.1 i; omega⟩, hx.2⟩
    · intro x₁ _ x₂ _ heq
      ext i
      exact Int.ofNat.inj (congrFun heq i)
    · intro z hz
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hz
      refine ⟨fun i => (z i).toNat, ?_, ?_⟩
      · simp only [finSetNat, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        have hcast : (fun i => (((z i).toNat : ℕ) : ℤ)) = z := by
          ext i; exact Int.toNat_of_nonneg (hz.1 i).1
        rw [hcast]
        exact ⟨fun i => by have := (hz.1 i).2; omega, hz.2⟩
      · ext i; exact Int.toNat_of_nonneg (hz.1 i).1
    · intro _ _; rfl
  exact hcard_sum

/-! ### Section 5: Group Conjugacy in Coordinates, Lex-Minimal Representatives, and Main Proof -/

theorem isPoly_affLe {k : ℕ} (f₁ f₂ : AffForm k) :
    IsPoly {x : Fin k → ℤ | evalAff f₁ x ≤ evalAff f₂ x} := by
  have hEq : {x : Fin k → ℤ | evalAff f₁ x ≤ evalAff f₂ x} =
      (BasicPoly.toSet ⟨[affSub f₂ f₁], []⟩) := by
    ext x
    simp only [BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
      List.not_mem_nil, IsEmpty.forall_iff, imp_true_iff, and_true, evalAff_sub]
    omega
  rw [hEq]
  exact isPoly_basic _

theorem isPoly_affEq {k : ℕ} (f₁ f₂ : AffForm k) :
    IsPoly {x : Fin k → ℤ | evalAff f₁ x = evalAff f₂ x} := by
  have hEq : {x : Fin k → ℤ | evalAff f₁ x = evalAff f₂ x} =
      (BasicPoly.toSet ⟨[affSub f₁ f₂, affSub f₂ f₁], []⟩) := by
    ext x
    simp only [BasicPoly.toSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, imp_true_iff, and_true, evalAff_sub]
    omega
  rw [hEq]
  exact isPoly_basic _

def affFinSum {k n : ℕ} (g : Fin n → AffForm k) : AffForm k :=
  (fun i => ∑ j : Fin n, (g j).1 i, ∑ j : Fin n, (g j).2)

theorem evalAff_finSum {k n : ℕ} (g : Fin n → AffForm k) (x : Fin k → ℤ) :
    evalAff (affFinSum g) x = ∑ j : Fin n, evalAff (g j) x := by
  simp only [affFinSum, evalAff, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

-- Integer exponent evaluation in an abelian subgroup A ≤ G
def evalZVec {G : Type} [Group G] {A : Subgroup G} :
    ∀ {d : ℕ}, (Fin d → A) → (Fin d → ℤ) → A
  | 0, _, _ => 1
  | _ + 1, a, v => a 0 ^ v 0 * evalZVec (fun i => a i.succ) (fun i => v i.succ)

theorem evalZVec_zero {G : Type} [Group G] {A : Subgroup G} {d : ℕ} (a : Fin d → A) :
    evalZVec a 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [evalZVec, Pi.zero_apply, zpow_zero, one_mul]
    exact ih (fun i => a i.succ)

theorem evalZVec_add {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {d : ℕ} (a : Fin d → A) (u v : Fin d → ℤ) :
    evalZVec a (u + v) = evalZVec a u * evalZVec a v := by
  have hcomm : ∀ x y : A, x * y = y * x := fun x y => Subtype.ext (hcommA x.1 x.2 y.1 y.2)
  induction d with
  | zero => simp [evalZVec]
  | succ d ih =>
    rw [evalZVec, Pi.add_apply, zpow_add]
    have htail : evalZVec (fun i => a i.succ) (fun i => (u + v) i.succ) =
        evalZVec (fun i => a i.succ) (fun i => u i.succ) *
          evalZVec (fun i => a i.succ) (fun i => v i.succ) :=
      ih (fun i => a i.succ) (fun i => u i.succ) (fun i => v i.succ)
    rw [htail]
    calc a 0 ^ u 0 * a 0 ^ v 0 *
          (evalZVec (fun i => a i.succ) (fun i => u i.succ) *
            evalZVec (fun i => a i.succ) (fun i => v i.succ))
      _ = a 0 ^ u 0 *
          (a 0 ^ v 0 * evalZVec (fun i => a i.succ) (fun i => u i.succ)) *
          evalZVec (fun i => a i.succ) (fun i => v i.succ) := by group
      _ = a 0 ^ u 0 *
          (evalZVec (fun i => a i.succ) (fun i => u i.succ) * a 0 ^ v 0) *
          evalZVec (fun i => a i.succ) (fun i => v i.succ) := by
        rw [hcomm (a 0 ^ v 0) _]
      _ = (a 0 ^ u 0 * evalZVec (fun i => a i.succ) (fun i => u i.succ)) *
          (a 0 ^ v 0 * evalZVec (fun i => a i.succ) (fun i => v i.succ)) := by group

theorem evalZVec_neg {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {d : ℕ} (a : Fin d → A) (u : Fin d → ℤ) :
    evalZVec a (-u) = (evalZVec a u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← evalZVec_add hcommA, neg_add_cancel, evalZVec_zero]

theorem evalZVec_sub {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {d : ℕ} (a : Fin d → A) (u v : Fin d → ℤ) :
    evalZVec a (u - v) = evalZVec a u * (evalZVec a v)⁻¹ := by
  rw [sub_eq_add_neg, evalZVec_add hcommA, evalZVec_neg hcommA]

theorem evalZVec_natSmul {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {d : ℕ} (a : Fin d → A) (n : ℕ) (u : Fin d → ℤ) :
    evalZVec a ((n : ℤ) • u) = (evalZVec a u) ^ n := by
  induction n with
  | zero => simp [evalZVec_zero]
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℤ) • u = (n : ℤ) • u + u := by
      ext i; simp [Pi.smul_apply, add_mul]
    rw [h1, evalZVec_add hcommA, ih, pow_succ]

theorem evalZVec_smul {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {d : ℕ} (a : Fin d → A) (c : ℤ) (u : Fin d → ℤ) :
    evalZVec a (c • u) = (evalZVec a u) ^ c := by
  cases c with
  | ofNat n =>
    change evalZVec a ((n : ℤ) • u) = (evalZVec a u) ^ (n : ℤ)
    rw [evalZVec_natSmul hcommA, zpow_natCast]
  | negSucc n =>
    have hneg : (Int.negSucc n) • u = -(((n + 1 : ℕ) : ℤ) • u) := by
      ext i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.negSucc_eq, Nat.cast_add,
        Nat.cast_one]
      ring
    rw [hneg, evalZVec_neg hcommA, evalZVec_natSmul hcommA, zpow_negSucc]

theorem evalZVec_finSum {G : Type} [Group G] {A : Subgroup G}
    (hcommA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {d m : ℕ} (a : Fin d → A)
    (M : Fin m → Fin d → ℤ) (w : Fin m → ℤ) :
    evalZVec a (∑ j : Fin m, w j • M j) = evalZVec (fun j => evalZVec a (M j)) w := by
  induction m with
  | zero => simp [evalZVec_zero, evalZVec]
  | succ m ih =>
    rw [Fin.sum_univ_succ, evalZVec_add hcommA, evalZVec_smul hcommA, ih]
    rfl

theorem evalZVec_eq_prodPowList {G : Type} [Group G] {A : Subgroup G} {ι : Type}
    (f : ι → A) (exp : ι → ℕ) :
    ∀ {d : ℕ} (g : Fin d → ι),
      evalZVec (fun i => f (g i)) (fun i => (exp (g i) : ℤ)) =
        EvettsWalks.prodPowList f exp (List.ofFn g)
  | 0, _ => rfl
  | _ + 1, g => by
    rw [List.ofFn_succ, EvettsWalks.prodPowList, evalZVec, zpow_natCast,
      evalZVec_eq_prodPowList f exp (fun i => g i.succ)]

def conjA {G : Type} [Group G] (A : Subgroup G) [hN : A.Normal] (h : G) (x : A) : A :=
  ⟨h * x.1 * h⁻¹, hN.conj_mem x.1 x.2 h⟩

theorem conjA_mul {G : Type} [Group G] (A : Subgroup G) [A.Normal] (h : G) (x y : A) :
    conjA A h (x * y) = conjA A h x * conjA A h y := by
  apply Subtype.ext; simp only [conjA, Subgroup.coe_mul]; group

theorem conjA_inv {G : Type} [Group G] (A : Subgroup G) [A.Normal] (h : G) (x : A) :
    conjA A h x⁻¹ = (conjA A h x)⁻¹ := by
  apply Subtype.ext; simp only [conjA, Subgroup.coe_inv]; group

theorem conjA_npow {G : Type} [Group G] (A : Subgroup G) [A.Normal] (h : G) (x : A) (n : ℕ) :
    conjA A h (x ^ n) = (conjA A h x) ^ n := by
  induction n with
  | zero => ext; simp [conjA]
  | succ n ih => rw [pow_succ, conjA_mul, ih, pow_succ]

theorem conjA_zpow {G : Type} [Group G] (A : Subgroup G) [A.Normal] (h : G) (x : A) (c : ℤ) :
    conjA A h (x ^ c) = (conjA A h x) ^ c := by
  cases c with
  | ofNat n =>
    change conjA A h (x ^ (n : ℤ)) = (conjA A h x) ^ (n : ℤ)
    rw [zpow_natCast, zpow_natCast, conjA_npow]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, conjA_inv, conjA_npow]

theorem conjA_evalZVec {G : Type} [Group G] (A : Subgroup G) [A.Normal] (h : G) :
    ∀ {d : ℕ} (a : Fin d → A) (v : Fin d → ℤ),
      conjA A h (evalZVec a v) = evalZVec (fun i => conjA A h (a i)) v
  | 0, _, _ => by ext; simp [evalZVec, conjA]
  | _ + 1, a, v => by
    simp only [evalZVec, conjA_mul, conjA_zpow]
    rw [conjA_evalZVec A h (fun i => a i.succ) (fun i => v i.succ)]

-- Finite span over ℤ parameterized by Fin
theorem mem_span_range_iff {M : Type*} [AddCommGroup M] :
    ∀ {f : ℕ} (k : Fin f → M) (v : M),
      v ∈ Submodule.span ℤ (Set.range k) ↔
        ∃ lam : Fin f → ℤ, v = ∑ j : Fin f, lam j • k j
  | 0, k, v => by
    have hempty : Set.range k = ∅ := by
      ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, _⟩; exact Fin.elim0 j
    rw [hempty, Submodule.span_empty, Submodule.mem_bot]
    exact ⟨fun hv => ⟨Fin.elim0, by simp [hv]⟩, fun ⟨_, hv⟩ => by simpa using hv⟩
  | f + 1, k, v => by
    have hins : Set.range k = insert (k 0) (Set.range (fun j : Fin f => k j.succ)) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j₀ => Or.inr ⟨j₀, rfl⟩) j
      · rintro (rfl | ⟨j₀, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j₀.succ, rfl⟩
    rw [hins, Submodule.span_insert, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      obtain ⟨lam_tl, rfl⟩ := (mem_span_range_iff (fun j => k j.succ) z).mp hz
      refine ⟨Fin.cons c lam_tl, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨lam, rfl⟩
      refine ⟨lam 0 • k 0, Submodule.mem_span_singleton.mpr ⟨lam 0, rfl⟩,
        ∑ j : Fin f, lam j.succ • k j.succ,
        (mem_span_range_iff (fun j => k j.succ) _).mpr ⟨fun j => lam j.succ, rfl⟩, ?_⟩
      rw [Fin.sum_univ_succ]

-- Strict partial order finite minimum helper
theorem exists_min_of_irrefl_trans {α : Type*} (R : α → α → Prop)
    (hirrefl : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ (s : Finset α), s.Nonempty → ∃ m ∈ s, ∀ b ∈ s, ¬ R b m := by
  classical
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro hs; simp at hs
  · intro a s _ ih _
    by_cases hse : s.Nonempty
    · obtain ⟨m, hm_mem, hm_min⟩ := ih hse
      by_cases hRam : R a m
      · refine ⟨a, Finset.mem_insert_self a s, fun b hb hRba => ?_⟩
        rcases Finset.mem_insert.mp hb with heq | hbs
        · rw [heq] at hRba; exact hirrefl a hRba
        · exact hm_min b hbs (htrans b a m hRba hRam)
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun b hb hRbm => ?_⟩
        rcases Finset.mem_insert.mp hb with heq | hbs
        · rw [heq] at hRbm; exact hRam hRbm
        · exact hm_min b hbs hRbm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      refine ⟨a, Finset.mem_singleton_self a, fun b hb => ?_⟩
      rw [Finset.mem_singleton.mp hb]
      exact hirrefl a

-- Lexicographic order on Q × (Fin d → ℤ)
def vecLexLt {d : ℕ} (x₁ x₂ : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → x₁ j = x₂ j) ∧ x₁ i < x₂ i

theorem vecLexLt_irrefl {d : ℕ} (x : Fin d → ℤ) : ¬ vecLexLt x x := by
  rintro ⟨i, -, hlt⟩; omega

theorem vecLexLt_trans {d : ℕ} {x₁ x₂ x₃ : Fin d → ℤ}
    (h₁₂ : vecLexLt x₁ x₂) (h₂₃ : vecLexLt x₂ x₃) : vecLexLt x₁ x₃ := by
  obtain ⟨i₁, heq₁, hlt₁⟩ := h₁₂
  obtain ⟨i₂, heq₂, hlt₂⟩ := h₂₃
  rcases lt_trichotomy i₁ i₂ with hij | rfl | hji
  · refine ⟨i₁, fun j hj => (heq₁ j hj).trans (heq₂ j (hj.trans hij)), ?_⟩
    rw [← heq₂ i₁ hij]; exact hlt₁
  · exact ⟨i₁, fun j hj => (heq₁ j hj).trans (heq₂ j hj), hlt₁.trans hlt₂⟩
  · refine ⟨i₂, fun j hj => (heq₁ j (hj.trans hji)).trans (heq₂ j hj), ?_⟩
    rw [heq₁ i₂ hji]; exact hlt₂

theorem vecLexLt_trichotomy {d : ℕ} (x₁ x₂ : Fin d → ℤ) :
    vecLexLt x₁ x₂ ∨ x₁ = x₂ ∨ vecLexLt x₂ x₁ := by
  classical
  by_cases heq : x₁ = x₂
  · exact Or.inr (Or.inl heq)
  · let diffSet : Finset (Fin d) := Finset.univ.filter (fun i => x₁ i ≠ x₂ i)
    have hne : diffSet.Nonempty := by
      by_contra hempty
      apply heq; ext i
      by_contra hdi
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩⟩
    let i₀ : Fin d := diffSet.min' hne
    have hi₀_ne : x₁ i₀ ≠ x₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem diffSet hne)).2
    have hbefore : ∀ j : Fin d, j < i₀ → x₁ j = x₂ j := by
      intro j hj
      by_contra hj_ne
      have hj_mem : j ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
      exact not_le.mpr hj (Finset.min'_le diffSet j hj_mem)
    rcases lt_trichotomy (x₁ i₀) (x₂ i₀) with hlt | heq_i₀ | hgt
    · exact Or.inl ⟨i₀, hbefore, hlt⟩
    · exact absurd heq_i₀ hi₀_ne
    · exact Or.inr (Or.inr ⟨i₀, fun j hj => (hbefore j hj).symm, hgt⟩)

def pairLexLt {Q : Type} {m d : ℕ} (equivQ : Q ≃ Fin m)
    (p₁ p₂ : Q × (Fin d → ℤ)) : Prop :=
  equivQ p₁.1 < equivQ p₂.1 ∨ (p₁.1 = p₂.1 ∧ vecLexLt p₁.2 p₂.2)

theorem pairLexLt_irrefl {Q : Type} {m d : ℕ} (equivQ : Q ≃ Fin m) (p : Q × (Fin d → ℤ)) :
    ¬ pairLexLt equivQ p p := by
  rintro (hlt | ⟨-, hv⟩)
  · exact lt_irrefl _ hlt
  · exact vecLexLt_irrefl p.2 hv

theorem pairLexLt_trans {Q : Type} {m d : ℕ} (equivQ : Q ≃ Fin m)
    {p₁ p₂ p₃ : Q × (Fin d → ℤ)}
    (h₁₂ : pairLexLt equivQ p₁ p₂) (h₂₃ : pairLexLt equivQ p₂ p₃) :
    pairLexLt equivQ p₁ p₃ := by
  rcases p₁ with ⟨q₁, x₁⟩
  rcases p₂ with ⟨q₂, x₂⟩
  rcases p₃ with ⟨q₃, x₃⟩
  rcases h₁₂ with hq₁₂ | ⟨hq₁₂, hv₁₂⟩
  · rcases h₂₃ with hq₂₃ | ⟨hq₂₃, -⟩
    · exact Or.inl (hq₁₂.trans hq₂₃)
    · dsimp only at hq₂₃; rw [← hq₂₃]; exact Or.inl hq₁₂
  · dsimp only at hq₁₂; subst hq₁₂
    rcases h₂₃ with hq₂₃ | ⟨hq₂₃, hv₂₃⟩
    · exact Or.inl hq₂₃
    · exact Or.inr ⟨hq₂₃, vecLexLt_trans hv₁₂ hv₂₃⟩

theorem pairLexLt_trichotomy {Q : Type} {m d : ℕ} (equivQ : Q ≃ Fin m)
    (p₁ p₂ : Q × (Fin d → ℤ)) :
    pairLexLt equivQ p₁ p₂ ∨ p₁ = p₂ ∨ pairLexLt equivQ p₂ p₁ := by
  rcases lt_trichotomy (equivQ p₁.1) (equivQ p₂.1) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hq : p₁.1 = p₂.1 := equivQ.injective heq
    rcases vecLexLt_trichotomy p₁.2 p₂.2 with hvlt | hveq | hvgt
    · exact Or.inl (Or.inr ⟨hq, hvlt⟩)
    · exact Or.inr (Or.inl (Prod.ext hq hveq))
    · exact Or.inr (Or.inr (Or.inr ⟨hq.symm, hvgt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

-- Convert List G (elements in S) <-> List ↥S
def subtypeListOfMem {G : Type} {S : Finset G} :
    ∀ (l : List G), (∀ x ∈ l, x ∈ S) → List ↥S
  | [], _ => []
  | g :: tl, h => ⟨g, h g List.mem_cons_self⟩ ::
      subtypeListOfMem tl (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem map_val_subtypeListOfMem {G : Type} {S : Finset G} (l : List G) (h : ∀ x ∈ l, x ∈ S) :
    (subtypeListOfMem l h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons g tl ih => simp [subtypeListOfMem, ih]

theorem length_subtypeListOfMem {G : Type} {S : Finset G} (l : List G) (h : ∀ x ∈ l, x ∈ S) :
    (subtypeListOfMem l h).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [subtypeListOfMem, ih]

end EvettsPoly

theorem OMA.solution : OMA.R_arxiv_2610_37334_R1.H1 := by
  classical
  intro G _ hva _ _ S hsym hgen
  open OMA.S_arxiv_2610_37334 OMA.R_arxiv_2610_37334_R1 EvettsPoly EvettsWalks in
  obtain ⟨A, hnormA, hfinQ, hcommA⟩ := exists_normal_abelian_finiteIndex hva
  have : A.Normal := hnormA
  have : Finite (G ⧸ A) := hfinQ
  let Q := G ⧸ A
  let _ : Fintype Q := Fintype.ofFinite Q
  let equivQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let E := Q × ↥S
  let d : ℕ := Fintype.card E
  let equivE : E ≃ Fin d := Fintype.equivFin E
  let enumE : List E := List.ofFn equivE.symm
  have hnodupE : enumE.Nodup := List.nodup_ofFn.mpr equivE.symm.injective
  have hfullE : ∀ e : E, e ∈ enumE :=
    fun e => List.mem_ofFn.mpr ⟨equivE e, equivE.symm_apply_apply e⟩
  let a : Fin d → A := fun i => schreierLabel A (equivE.symm i)
  -- Surjectivity of evalZVec a : (Fin d → ℤ) → A
  have hsurj_psi : Function.Surjective (evalZVec a) := by
    intro y
    obtain ⟨l, hl_prod⟩ := exists_subtypeList_of_mem_closure hsym hgen y.1
    have htele := telescoping_prod A hcommA enumE hnodupE hfullE 1 l
    have hend1 : walkEnd A 1 l = 1 := by
      rw [walkEnd_eq_mul, hl_prod, one_mul]
      exact (QuotientGroup.eq_one_iff y.1).mpr y.2
    rw [hend1, secMap_one, mul_one, one_mul, hl_prod] at htele
    refine ⟨fun i => (walkCounts A 1 l (equivE.symm i) : ℤ), ?_⟩
    rw [evalZVec_eq_prodPowList (schreierLabel A) (walkCounts A 1 l) equivE.symm]
    exact Subtype.ext htele
  -- Finite generation of ker (evalZVec a) via IsNoetherian ℤ (Fin d → ℤ)
  let K_sub : Submodule ℤ (Fin d → ℤ) :=
    { carrier := {v | evalZVec a v = 1}
      zero_mem' := evalZVec_zero a
      add_mem' := fun {u v} hu hv => by
        show evalZVec a (u + v) = 1
        rw [evalZVec_add hcommA, hu, hv, one_mul]
      smul_mem' := fun c {v} hv => by
        show evalZVec a (c • v) = 1
        rw [evalZVec_smul hcommA, hv, one_zpow] }
  obtain ⟨B_fin, hB_span⟩ := IsNoetherian.noetherian K_sub
  let f : ℕ := Fintype.card ↥B_fin
  let equivB : Fin f ≃ ↥B_fin := (Fintype.equivFin ↥B_fin).symm
  let k_gen : Fin f → (Fin d → ℤ) := fun j => (equivB j).1
  have hker_iff : ∀ v : Fin d → ℤ,
      evalZVec a v = 1 ↔ ∃ lam : Fin f → ℤ, v = ∑ j : Fin f, lam j • k_gen j := by
    intro v
    have hset : (B_fin : Set (Fin d → ℤ)) = Set.range k_gen := by
      ext x
      simp only [Finset.mem_coe, Set.mem_range, k_gen]
      exact ⟨fun hx => ⟨equivB.symm ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ => hj ▸ (equivB j).2⟩
    change v ∈ K_sub ↔ _
    rw [← hB_span, hset, mem_span_range_iff]
  have mem_A_iff_mk'_eq_one : ∀ g : G, g ∈ A ↔ QuotientGroup.mk' A g = 1 := by
    intro g
    have hker : g ∈ (QuotientGroup.mk' A).ker ↔ QuotientGroup.mk' A g = 1 := MonoidHom.mem_ker
    rwa [QuotientGroup.ker_mk' A] at hker
  -- Lifted conjugation action and cocycle on ℤ^d
  let M_mat : Q → Fin d → (Fin d → ℤ) :=
    fun t i => Classical.choose (hsurj_psi (conjA A (secMap A t) (a i)))
  have hM_mat : ∀ (t : Q) (i : Fin d),
      evalZVec a (M_mat t i) = conjA A (secMap A t) (a i) :=
    fun t i => Classical.choose_spec (hsurj_psi (conjA A (secMap A t) (a i)))
  let linAct : Q → (Fin d → ℤ) → (Fin d → ℤ) :=
    fun t v => ∑ i : Fin d, v i • M_mat t i
  have hlinAct : ∀ (t : Q) (v : Fin d → ℤ),
      evalZVec a (linAct t v) = conjA A (secMap A t) (evalZVec a v) := by
    intro t v
    rw [evalZVec_finSum hcommA, conjA_evalZVec]
    have hfun : (fun j => evalZVec a (M_mat t j)) = fun i => conjA A (secMap A t) (a i) :=
      funext (hM_mat t)
    rw [hfun]
  have hcocycle_mem : ∀ t q : Q,
      secMap A t * secMap A q * (secMap A t)⁻¹ * (secMap A (t * q * t⁻¹))⁻¹ ∈ A := by
    intro t q
    rw [mem_A_iff_mk'_eq_one]
    simp only [map_mul, map_inv, mk_secMap]
    group
  let cocycle : Q → Q → (Fin d → ℤ) := fun t q =>
    Classical.choose (hsurj_psi ⟨_, hcocycle_mem t q⟩)
  have hcocycle : ∀ t q : Q,
      secMap A t * secMap A q * (secMap A t)⁻¹ =
        ((evalZVec a (cocycle t q) : A) : G) * secMap A (t * q * t⁻¹) := by
    intro t q
    have h := congrArg Subtype.val (Classical.choose_spec (hsurj_psi ⟨_, hcocycle_mem t q⟩))
    dsimp only at h
    calc secMap A t * secMap A q * (secMap A t)⁻¹
      _ = (secMap A t * secMap A q * (secMap A t)⁻¹ * (secMap A (t * q * t⁻¹))⁻¹) *
            secMap A (t * q * t⁻¹) := by group
      _ = ((evalZVec a (cocycle t q) : A) : G) * secMap A (t * q * t⁻¹) := by rw [← h]
  have hconj_formula : ∀ (u v₁ : Fin d → ℤ) (t q₁ : Q),
      let h : G := ((evalZVec a u : A) : G) * secMap A t
      let q₂ : Q := t * q₁ * t⁻¹
      h * (((evalZVec a v₁ : A) : G) * secMap A q₁) * h⁻¹ =
        ((evalZVec a (linAct t v₁ + cocycle t q₁ + u - linAct q₂ u) : A) : G) * secMap A q₂ := by
    intro u v₁ t q₁
    dsimp only
    set q₂ : Q := t * q₁ * t⁻¹
    have hstep1 : secMap A t * (((evalZVec a v₁ : A) : G) * secMap A q₁) * (secMap A t)⁻¹ =
        ((evalZVec a (linAct t v₁ + cocycle t q₁) : A) : G) * secMap A q₂ := by
      have h1 : secMap A t * (((evalZVec a v₁ : A) : G) * secMap A q₁) * (secMap A t)⁻¹ =
          (secMap A t * (evalZVec a v₁ : G) * (secMap A t)⁻¹) *
            (secMap A t * secMap A q₁ * (secMap A t)⁻¹) := by group
      have h2 : secMap A t * (evalZVec a v₁ : G) * (secMap A t)⁻¹ =
          ((evalZVec a (linAct t v₁) : A) : G) := by
        rw [hlinAct]; rfl
      rw [h1, h2, hcocycle t q₁, ← mul_assoc, ← Subgroup.coe_mul, ← evalZVec_add hcommA]
    have hstep2 : ∀ w : Fin d → ℤ,
        ((evalZVec a u : A) : G) * (((evalZVec a w : A) : G) * secMap A q₂) *
          ((evalZVec a u : A) : G)⁻¹ =
        ((evalZVec a (w + u - linAct q₂ u) : A) : G) * secMap A q₂ := by
      intro w
      have h1 : ((evalZVec a u : A) : G) * (((evalZVec a w : A) : G) * secMap A q₂) *
          ((evalZVec a u : A) : G)⁻¹ =
          ((evalZVec a u : A) : G) * ((evalZVec a w : A) : G) *
            (secMap A q₂ * ((evalZVec a u : A) : G)⁻¹ * (secMap A q₂)⁻¹) * secMap A q₂ := by
        group
      have h2 : secMap A q₂ * ((evalZVec a u : A) : G)⁻¹ * (secMap A q₂)⁻¹ =
          ((evalZVec a (linAct q₂ u) : A) : G)⁻¹ := by
        rw [hlinAct]; dsimp [conjA]; group
      have h3 : w + u - linAct q₂ u = u + w - linAct q₂ u := by abel
      rw [h1, h2, h3, evalZVec_sub hcommA, evalZVec_add hcommA, Subgroup.coe_mul,
        Subgroup.coe_mul, Subgroup.coe_inv]
    have hassoc : (((evalZVec a u : A) : G) * secMap A t) *
          (((evalZVec a v₁ : A) : G) * secMap A q₁) *
          (((evalZVec a u : A) : G) * secMap A t)⁻¹ =
        ((evalZVec a u : A) : G) *
          (secMap A t * (((evalZVec a v₁ : A) : G) * secMap A q₁) * (secMap A t)⁻¹) *
          ((evalZVec a u : A) : G)⁻¹ := by group
    rw [hassoc, hstep1, hstep2]
  have hisConj_iff : ∀ (v₁ v₂ : Fin d → ℤ) (q₁ q₂ : Q),
      IsConj (((evalZVec a v₁ : A) : G) * secMap A q₁)
        (((evalZVec a v₂ : A) : G) * secMap A q₂) ↔
      ∃ t : Q, t * q₁ * t⁻¹ = q₂ ∧
        ∃ u : Fin d → ℤ, ∃ lam : Fin f → ℤ,
          linAct t v₁ + cocycle t q₁ + u - linAct q₂ u - v₂ =
            ∑ j : Fin f, lam j • k_gen j := by
    intro v₁ v₂ q₁ q₂
    rw [isConj_iff]
    constructor
    · rintro ⟨h, hh⟩
      let t : Q := QuotientGroup.mk' A h
      have hmemA : h * (secMap A t)⁻¹ ∈ A := by
        rw [mem_A_iff_mk'_eq_one, map_mul, map_inv, mk_secMap]
        exact mul_inv_cancel t
      obtain ⟨u, hu⟩ := hsurj_psi ⟨h * (secMap A t)⁻¹, hmemA⟩
      have hh_eq : h = ((evalZVec a u : A) : G) * secMap A t := by
        have hu_val := congrArg Subtype.val hu
        dsimp only at hu_val
        calc h = (h * (secMap A t)⁻¹) * secMap A t := by group
          _ = ((evalZVec a u : A) : G) * secMap A t := by rw [← hu_val]
      rw [hh_eq, hconj_formula] at hh
      have hq_eq : t * q₁ * t⁻¹ = q₂ := by
        have hmk := congrArg (QuotientGroup.mk' A) hh
        have h1 : QuotientGroup.mk' A
            ((evalZVec a (linAct t v₁ + cocycle t q₁ + u - linAct (t * q₁ * t⁻¹) u) : A) : G) = 1 :=
          (mem_A_iff_mk'_eq_one _).mp (evalZVec a _).2
        have h2 : QuotientGroup.mk' A ((evalZVec a v₂ : A) : G) = 1 :=
          (mem_A_iff_mk'_eq_one _).mp (evalZVec a v₂).2
        rw [map_mul, map_mul, h1, h2, mk_secMap, mk_secMap, one_mul, one_mul] at hmk
        exact hmk
      rw [hq_eq] at hh
      have ha_eq : evalZVec a (linAct t v₁ + cocycle t q₁ + u - linAct q₂ u) = evalZVec a v₂ := by
        apply Subtype.ext
        exact mul_right_cancel hh
      have hsub1 : evalZVec a (linAct t v₁ + cocycle t q₁ + u - linAct q₂ u - v₂) = 1 := by
        rw [evalZVec_sub hcommA, ha_eq, mul_inv_cancel]
      obtain ⟨lam, hlam⟩ := (hker_iff _).mp hsub1
      exact ⟨t, hq_eq, u, lam, hlam⟩
    · rintro ⟨t, rfl, u, lam, hlam⟩
      refine ⟨((evalZVec a u : A) : G) * secMap A t, ?_⟩
      rw [hconj_formula]
      have hsub1 : evalZVec a (linAct t v₁ + cocycle t q₁ + u - linAct (t * q₁ * t⁻¹) u - v₂) = 1 :=
        (hker_iff _).mpr ⟨lam, hlam⟩
      rw [evalZVec_sub hcommA] at hsub1
      have ha_eq : evalZVec a (linAct t v₁ + cocycle t q₁ + u - linAct (t * q₁ * t⁻¹) u) =
          evalZVec a v₂ := eq_of_mul_inv_eq_one hsub1
      rw [ha_eq]
  -- Step 1: Polyhedrality of conjSet q₁ q₂ ⊆ (Fin (d + d) → ℤ)
  let conjSet : Q → Q → Set (Fin (d + d) → ℤ) := fun q₁ q₂ =>
    ⋃ t ∈ (Finset.univ : Finset Q).filter (fun t => t * q₁ * t⁻¹ = q₂),
      {v : Fin (d + d) → ℤ | ∃ w : Fin (d + f) → ℤ,
        appendVec v w ∈
          ⋂ m ∈ (Finset.univ : Finset (Fin d)), {z : Fin ((d + d) + (d + f)) → ℤ |
            evalAff
              (affSub
                (affAdd
                  (affAdd
                    (affFinSum fun i : Fin d =>
                      affScale (M_mat t i m) (affVar (Fin.castAdd (d + f) (Fin.castAdd d i))))
                    (affConst _ (cocycle t q₁ m)))
                  (affSub
                    (affVar (Fin.natAdd (d + d) (Fin.castAdd f m)))
                    (affFinSum fun i : Fin d =>
                      affScale (M_mat q₂ i m) (affVar (Fin.natAdd (d + d) (Fin.castAdd f i))))))
                (affVar (Fin.castAdd (d + f) (Fin.natAdd d m)))) z =
            evalAff
              (affFinSum fun j : Fin f =>
                affScale (k_gen j m) (affVar (Fin.natAdd (d + d) (Fin.natAdd d j)))) z}}
  have hconjSet_poly : ∀ q₁ q₂ : Q, IsPoly (conjSet q₁ q₂) := by
    intro q₁ q₂
    apply isPoly_biUnion
    intro t _
    apply isPoly_exists_vec (d + f)
    exact isPoly_biInter _ _ fun m _ => isPoly_affEq _ _
  have hconjSet_iff : ∀ (q₁ q₂ : Q) (v₁ v₂ : Fin d → ℤ),
      appendVec v₁ v₂ ∈ conjSet q₁ q₂ ↔
        IsConj (((evalZVec a v₁ : A) : G) * secMap A q₁)
          (((evalZVec a v₂ : A) : G) * secMap A q₂) := by
    intro q₁ q₂ v₁ v₂
    rw [hisConj_iff]
    simp only [conjSet, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨t, hqt, w, hw⟩
      let u : Fin d → ℤ := fun i => w (Fin.castAdd f i)
      let lam : Fin f → ℤ := fun j => w (Fin.natAdd d j)
      refine ⟨t, hqt, u, lam, ?_⟩
      ext m
      have hm := hw m trivial
      simp only [evalAff_sub, evalAff_add, evalAff_finSum, evalAff_scale, evalAff_var,
        evalAff_const, appendVec_left, appendVec_right] at hm
      simp only [linAct, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hcomm1 : ∀ i : Fin d, v₁ i * M_mat t i m = M_mat t i m * v₁ i := fun _ => mul_comm _ _
      have hcomm2 : ∀ i : Fin d, u i * M_mat q₂ i m = M_mat q₂ i m * u i := fun _ => mul_comm _ _
      have hcomm3 : ∀ j : Fin f, lam j * k_gen j m = k_gen j m * lam j := fun _ => mul_comm _ _
      simp_rw [hcomm1, hcomm2, hcomm3]
      linarith
    · rintro ⟨t, hqt, u, lam, hlam⟩
      refine ⟨t, hqt, appendVec u lam, fun m _ => ?_⟩
      have hm := congrFun hlam m
      simp only [linAct, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hm
      simp only [evalAff_sub, evalAff_add, evalAff_finSum, evalAff_scale, evalAff_var,
        evalAff_const, appendVec_left, appendVec_right]
      have hcomm1 : ∀ i : Fin d, M_mat t i m * v₁ i = v₁ i * M_mat t i m := fun _ => mul_comm _ _
      have hcomm2 : ∀ i : Fin d, M_mat q₂ i m * u i = u i * M_mat q₂ i m := fun _ => mul_comm _ _
      have hcomm3 : ∀ j : Fin f, k_gen j m * lam j = lam j * k_gen j m := fun _ => mul_comm _ _
      simp_rw [hcomm1, hcomm2, hcomm3]
      linarith
  -- Step 2: Polyhedrality of walkSet q ⊆ (Fin (1 + d) → ℤ)
  let validSubsets : Finset (Finset (Fin d)) :=
    Finset.univ.filter fun B =>
      ∀ i ∈ B, ∃ p : List ↥S,
        walkEnd A 1 p = (equivE.symm i).1 ∧
          ∀ e : E, walkCounts A 1 p e ≠ 0 → equivE e ∈ B
  let nIdx : Fin (1 + d) := Fin.castAdd d 0
  let xIdx : Fin d → Fin (1 + d) := fun i => Fin.natAdd 1 i
  let outAff : Q → AffForm (1 + d) := fun u =>
    affFinSum fun i : Fin d =>
      affScale (if (equivE.symm i).1 = u then 1 else 0) (affVar (xIdx i))
  let inAff : Q → AffForm (1 + d) := fun u =>
    affFinSum fun i : Fin d =>
      affScale
        (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then 1 else 0)
        (affVar (xIdx i))
  let walkSet : Q → Set (Fin (1 + d) → ℤ) := fun q =>
    (⋂ i ∈ (Finset.univ : Finset (Fin d)),
      {w : Fin (1 + d) → ℤ | evalAff (affConst _ 0) w ≤ evalAff (affVar (xIdx i)) w}) ∩
    {w : Fin (1 + d) → ℤ |
      evalAff (affFinSum fun i : Fin d => affVar (xIdx i)) w ≤ evalAff (affVar nIdx) w} ∩
    (⋂ u ∈ (Finset.univ : Finset Q),
      {w : Fin (1 + d) → ℤ |
        evalAff (affAdd (outAff u) (affConst _ (if u = q then 1 else 0))) w =
        evalAff (affAdd (inAff u) (affConst _ (if u = (1 : Q) then 1 else 0))) w}) ∩
    (⋃ B ∈ validSubsets,
      (⋂ i ∈ B, {w : Fin (1 + d) → ℤ | evalAff (affConst _ 1) w ≤ evalAff (affVar (xIdx i)) w}) ∩
      (⋂ i ∈ Bᶜ, {w : Fin (1 + d) → ℤ | evalAff (affVar (xIdx i)) w = evalAff (affConst _ 0) w}))
  have hwalkSet_poly : ∀ q : Q, IsPoly (walkSet q) := by
    intro q
    refine isPoly_inter (isPoly_inter (isPoly_inter ?_ ?_) ?_) ?_
    · exact isPoly_biInter _ _ fun i _ => isPoly_affLe _ _
    · exact isPoly_affLe _ _
    · exact isPoly_biInter _ _ fun u _ => isPoly_affEq _ _
    · refine isPoly_biUnion _ _ fun B _ => isPoly_inter ?_ ?_
      · exact isPoly_biInter _ _ fun i _ => isPoly_affLe _ _
      · exact isPoly_biInter _ _ fun i _ => isPoly_affEq _ _
  have hwalkSet_iff : ∀ (q : Q) (n : ℕ) (x : Fin d → ℤ),
      appendVec (fun _ : Fin 1 => (n : ℤ)) x ∈ walkSet q ↔
        (∀ i : Fin d, 0 ≤ x i) ∧
          ∃ l : List ↥S, l.length ≤ n ∧ walkEnd A 1 l = q ∧
            ∀ i : Fin d, (walkCounts A 1 l (equivE.symm i) : ℤ) = x i := by
    intro q n x
    have hw_n : appendVec (fun _ : Fin 1 => (n : ℤ)) x nIdx = (n : ℤ) :=
      appendVec_left _ 0 x
    have hw_x : ∀ i : Fin d, appendVec (fun _ : Fin 1 => (n : ℤ)) x (xIdx i) = x i :=
      fun i => appendVec_right _ x i
    constructor
    · rintro ⟨⟨⟨hnonneg, hlen⟩, hbal_z⟩, hreach_z⟩
      have hx0 : ∀ i : Fin d, 0 ≤ x i := by
        intro i
        have h := Set.mem_iInter₂.mp hnonneg i (Finset.mem_univ i)
        simp only [Set.mem_ofPred_eq, evalAff_const, evalAff_var, hw_x] at h
        exact h
      let xNat : E → ℕ := fun e => (x (equivE e)).toNat
      have hxNat_cast : ∀ i : Fin d, (xNat (equivE.symm i) : ℤ) = x i := by
        intro i
        dsimp [xNat]
        rw [equivE.apply_symm_apply, Int.toNat_of_nonneg (hx0 i)]
      have hbal : isBalanced A 1 q xNat := by
        intro u
        have hu_eq := Set.mem_iInter₂.mp hbal_z u (Finset.mem_univ u)
        simp only [Set.mem_ofPred_eq, evalAff_add, evalAff_const, outAff, inAff,
          evalAff_finSum, evalAff_scale, evalAff_var, hw_x] at hu_eq
        have hout_lhs : (∑ i : Fin d, (if (equivE.symm i).1 = u then (1 : ℤ) else 0) * x i) =
            ∑ i : Fin d, (if (equivE.symm i).1 = u then (1 : ℤ) else 0) * (xNat (equivE.symm i) : ℤ) :=
          Finset.sum_congr rfl fun i _ => by rw [hxNat_cast i]
        rw [hout_lhs] at hu_eq
        have hout_eq' : ∑ i : Fin d,
            (if (equivE.symm i).1 = u then (1 : ℤ) else 0) * (xNat (equivE.symm i) : ℤ) =
            ((∑ s : ↥S, xNat (u, s) : ℕ) : ℤ) := by
          have hbij := Equiv.sum_comp equivE.symm
            (fun e : E => (if e.1 = u then (1 : ℤ) else 0) * (xNat e : ℤ))
          rw [hbij, Fintype.sum_prod_type]
          push_cast
          rw [Finset.sum_eq_single u]
          · simp
          · intro u' _ hu'; simp [hu']
          · intro h; exact absurd (Finset.mem_univ u) h
        have hin_eq' : ∑ i : Fin d,
            (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then (1 : ℤ) else 0) *
              (xNat (equivE.symm i) : ℤ) =
            ((∑ e ∈ Finset.univ.filter (fun e : E => e.1 * QuotientGroup.mk' A e.2.1 = u),
              xNat e : ℕ) : ℤ) := by
          have hbij := Equiv.sum_comp equivE.symm
            (fun e : E => (if e.1 * QuotientGroup.mk' A e.2.1 = u then (1 : ℤ) else 0) * (xNat e : ℤ))
          rw [hbij, Finset.sum_filter]
          push_cast
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        have hin_lhs : (∑ i : Fin d,
            (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then (1 : ℤ) else 0) * x i) =
            ∑ i : Fin d,
              (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then (1 : ℤ) else 0) *
                (xNat (equivE.symm i) : ℤ) :=
          Finset.sum_congr rfl fun i _ => by rw [hxNat_cast i]
        rw [hout_eq', hin_lhs, hin_eq'] at hu_eq
        apply Nat.cast_inj (R := ℤ) |>.mp
        push_cast at hu_eq ⊢
        split_ifs at hu_eq ⊢ <;> omega
      have hreach : ∀ e : E, xNat e ≠ 0 →
          ∃ p : List ↥S, walkEnd A 1 p = e.1 ∧ ∀ e' : E, walkCounts A 1 p e' ≠ 0 → xNat e' ≠ 0 := by
        obtain ⟨B, hB_mem, hB_pos, hB_zero⟩ := Set.mem_iUnion₂.mp hreach_z
        have hB_valid := (Finset.mem_filter.mp hB_mem).2
        intro e he_nz
        have hiB : equivE e ∈ B := by
          by_contra hnotB
          have hz0 := Set.mem_iInter₂.mp hB_zero (equivE e) (Finset.mem_compl.mpr hnotB)
          simp only [Set.mem_ofPred_eq, evalAff_var, evalAff_const, hw_x] at hz0
          apply he_nz
          dsimp [xNat]; rw [hz0]; rfl
        obtain ⟨p, hp_end, hp_cnt⟩ := hB_valid (equivE e) hiB
        rw [equivE.symm_apply_apply] at hp_end
        refine ⟨p, hp_end, fun e' he'_nz => ?_⟩
        have he'B := hp_cnt e' he'_nz
        have hpos' := Set.mem_iInter₂.mp hB_pos (equivE e') he'B
        simp only [Set.mem_ofPred_eq, evalAff_const, evalAff_var, hw_x] at hpos'
        dsimp [xNat]; omega
      obtain ⟨l, hl_end, hl_cnt⟩ := exists_walk_of_balanced_reachable A 1 q xNat hbal hreach
      have hl_len : l.length ≤ n := by
        simp only [Set.mem_ofPred_eq, evalAff_finSum, evalAff_var, hw_x, hw_n] at hlen
        have hsum_nat : l.length = ∑ i : Fin d, xNat (equivE.symm i) := by
          rw [← sum_walkCounts A 1 l, hl_cnt]
          exact (Equiv.sum_comp equivE.symm xNat).symm
        have hsum_z : ((l.length : ℕ) : ℤ) = ∑ i : Fin d, x i := by
          rw [hsum_nat, Nat.cast_sum]
          exact Finset.sum_congr rfl fun i _ => hxNat_cast i
        omega
      refine ⟨hx0, l, hl_len, hl_end, fun i => ?_⟩
      rw [hl_cnt, hxNat_cast i]
    · rintro ⟨hx0, l, hl_len, hl_end, hl_cnt⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Set.mem_iInter₂]; intro i _
        simp only [Set.mem_ofPred_eq, evalAff_const, evalAff_var, hw_x]
        exact hx0 i
      · simp only [Set.mem_ofPred_eq, evalAff_finSum, evalAff_var, hw_x, hw_n]
        have hsum_eq : (∑ i : Fin d, x i) = ((l.length : ℕ) : ℤ) := by
          rw [← sum_walkCounts A 1 l, Nat.cast_sum, ← Equiv.sum_comp equivE.symm]
          exact Finset.sum_congr rfl fun i _ => (hl_cnt i).symm
        rw [hsum_eq]; exact_mod_cast hl_len
      · rw [Set.mem_iInter₂]; intro u _
        simp only [Set.mem_ofPred_eq, evalAff_add, evalAff_const, outAff, inAff,
          evalAff_finSum, evalAff_scale, evalAff_var, hw_x]
        have hbal := isBalanced_walkCounts A 1 l u
        rw [hl_end] at hbal
        have hout_eq : (∑ i : Fin d, (if (equivE.symm i).1 = u then (1 : ℤ) else 0) * x i) =
            ((∑ s : ↥S, walkCounts A 1 l (u, s) : ℕ) : ℤ) := by
          have hlhs : (∑ i : Fin d, (if (equivE.symm i).1 = u then (1 : ℤ) else 0) * x i) =
              ∑ i : Fin d,
                (if (equivE.symm i).1 = u then (1 : ℤ) else 0) *
                  (walkCounts A 1 l (equivE.symm i) : ℤ) :=
            Finset.sum_congr rfl fun i _ => by rw [hl_cnt i]
          rw [hlhs, Equiv.sum_comp equivE.symm
            (fun e : E => (if e.1 = u then (1 : ℤ) else 0) * (walkCounts A 1 l e : ℤ)),
            Fintype.sum_prod_type]
          push_cast
          rw [Finset.sum_eq_single u]
          · simp
          · intro u' _ hu'; simp [hu']
          · intro h; exact absurd (Finset.mem_univ u) h
        have hin_eq : (∑ i : Fin d,
            (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then (1 : ℤ) else 0) * x i) =
            ((∑ e ∈ Finset.univ.filter (fun e : E => e.1 * QuotientGroup.mk' A e.2.1 = u),
              walkCounts A 1 l e : ℕ) : ℤ) := by
          have hlhs : (∑ i : Fin d,
              (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then (1 : ℤ) else 0) * x i) =
              ∑ i : Fin d,
                (if (equivE.symm i).1 * QuotientGroup.mk' A (equivE.symm i).2.1 = u then (1 : ℤ) else 0) *
                  (walkCounts A 1 l (equivE.symm i) : ℤ) :=
            Finset.sum_congr rfl fun i _ => by rw [hl_cnt i]
          rw [hlhs, Equiv.sum_comp equivE.symm
            (fun e : E => (if e.1 * QuotientGroup.mk' A e.2.1 = u then (1 : ℤ) else 0) *
              (walkCounts A 1 l e : ℤ)), Finset.sum_filter]
          push_cast
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hout_eq, hin_eq]
        have hbal_z : (((∑ s : ↥S, walkCounts A 1 l (u, s)) + (if u = q then 1 else 0) : ℕ) : ℤ) =
            (((∑ e ∈ Finset.univ.filter (fun e : E => e.1 * QuotientGroup.mk' A e.2.1 = u),
              walkCounts A 1 l e) + (if u = (1 : Q) then 1 else 0) : ℕ) : ℤ) :=
          congrArg Nat.cast hbal
        rw [Nat.cast_add, Nat.cast_add] at hbal_z
        split_ifs at hbal_z ⊢ <;> push_cast at hbal_z ⊢ <;> exact hbal_z
      · rw [Set.mem_iUnion₂]
        let B₀ : Finset (Fin d) := Finset.univ.filter (fun i => walkCounts A 1 l (equivE.symm i) ≠ 0)
        have hB₀_valid : B₀ ∈ validSubsets := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
          have hnz : walkCounts A 1 l (equivE.symm i) ≠ 0 := (Finset.mem_filter.mp hi).2
          have hsrc_mem : (equivE.symm i).1 ∈ walkSrcs A 1 l := by
            have hcnt_pos : 0 < (walkSrcs A 1 l).count (equivE.symm i).1 := by
              have hle := walkCounts_le_count_walkSrcs A 1 l (equivE.symm i)
              omega
            exact List.count_pos_iff.mp hcnt_pos
          obtain ⟨l₁, l₂, hsplit, hend₁⟩ := mem_walkSrcs_split A 1 (equivE.symm i).1 l hsrc_mem
          refine ⟨l₁, hend₁, fun e he => ?_⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [equivE.symm_apply_apply]
          have hle : walkCounts A 1 l₁ e ≤ walkCounts A 1 l e := by
            rw [hsplit, walkCounts_append, Pi.add_apply]
            exact Nat.le_add_right _ _
          omega
        refine ⟨B₀, hB₀_valid, ?_, ?_⟩
        · rw [Set.mem_iInter₂]; intro i hi
          have hnz : walkCounts A 1 l (equivE.symm i) ≠ 0 := (Finset.mem_filter.mp hi).2
          simp only [Set.mem_ofPred_eq, evalAff_const, evalAff_var, hw_x]
          rw [← hl_cnt i]
          omega
        · rw [Set.mem_iInter₂]; intro i hi
          rw [Finset.mem_compl, Finset.mem_filter] at hi
          push Not at hi
          have hz0 : walkCounts A 1 l (equivE.symm i) = 0 := hi (Finset.mem_univ i)
          simp only [Set.mem_ofPred_eq, evalAff_var, evalAff_const, hw_x]
          rw [← hl_cnt i, hz0, Nat.cast_zero]
  -- Step 3: Polyhedrality of lexLtSet q₁ q₂ ⊆ (Fin (d + d) → ℤ)
  let lexLtSet : Q → Q → Set (Fin (d + d) → ℤ) := fun q₁ q₂ =>
    if equivQ q₁ < equivQ q₂ then Set.univ
    else if q₁ = q₂ then
      ⋃ i ∈ (Finset.univ : Finset (Fin d)),
        (⋂ j ∈ (Finset.univ : Finset (Fin d)).filter (· < i),
          {z : Fin (d + d) → ℤ |
            evalAff (affVar (Fin.castAdd d j)) z = evalAff (affVar (Fin.natAdd d j)) z}) ∩
        {z : Fin (d + d) → ℤ |
          evalAff (affAdd (affVar (Fin.castAdd d i)) (affConst _ 1)) z ≤
          evalAff (affVar (Fin.natAdd d i)) z}
    else ∅
  have hlexLtSet_poly : ∀ q₁ q₂ : Q, IsPoly (lexLtSet q₁ q₂) := by
    intro q₁ q₂
    dsimp only [lexLtSet]
    split_ifs
    · exact isPoly_univ _
    · refine isPoly_biUnion _ _ fun i _ => isPoly_inter ?_ (isPoly_affLe _ _)
      exact isPoly_biInter _ _ fun j _ => isPoly_affEq _ _
    · exact isPoly_empty _
  have hlexLtSet_iff : ∀ (q₁ q₂ : Q) (x₁ x₂ : Fin d → ℤ),
      appendVec x₁ x₂ ∈ lexLtSet q₁ q₂ ↔ pairLexLt equivQ (q₁, x₁) (q₂, x₂) := by
    intro q₁ q₂ x₁ x₂
    dsimp only [lexLtSet, pairLexLt]
    split_ifs with hlt hqq
    · simp [hlt]
    · subst hqq
      simp only [lt_irrefl, false_or, true_and, vecLexLt]
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨i, -, hbefore, hlt_i⟩
        simp only [Set.mem_ofPred_eq, evalAff_add, evalAff_var, evalAff_const,
          appendVec_left, appendVec_right] at hlt_i
        refine ⟨i, fun j hj => ?_, by omega⟩
        have hj_eq := Set.mem_iInter₂.mp hbefore j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        simpa only [Set.mem_ofPred_eq, evalAff_var, appendVec_left, appendVec_right] using hj_eq
      · rintro ⟨i, hbefore, hlt_i⟩
        refine ⟨i, Finset.mem_univ i, ?_, ?_⟩
        · rw [Set.mem_iInter₂]; intro j hj
          simp only [Set.mem_ofPred_eq, evalAff_var, appendVec_left, appendVec_right]
          exact hbefore j (Finset.mem_filter.mp hj).2
        · simp only [Set.mem_ofPred_eq, evalAff_add, evalAff_var, evalAff_const,
            appendVec_left, appendVec_right]
          omega
    · simp only [Set.mem_empty_iff_false, false_iff, not_or, not_and]
      exact ⟨hlt, fun h => absurd h hqq⟩
  -- Step 4: Canonical minimal set minWalkSet q ⊆ (Fin (1 + d) → ℤ)
  let projWalk1 : Fin (1 + d) → AffForm ((1 + d) + d) := fun j =>
    Fin.addCases
      (fun _ : Fin 1 => affVar (Fin.castAdd d (Fin.castAdd d 0)))
      (fun i : Fin d => affVar (Fin.natAdd (1 + d) i))
      j
  let projPair : Fin (d + d) → AffForm ((1 + d) + d) := fun j =>
    Fin.addCases
      (fun i : Fin d => affVar (Fin.natAdd (1 + d) i))
      (fun i : Fin d => affVar (Fin.castAdd d (Fin.natAdd 1 i)))
      j
  let betterExists : Q → Set (Fin (1 + d) → ℤ) := fun q =>
    ⋃ q' ∈ (Finset.univ : Finset Q),
      {w : Fin (1 + d) → ℤ | ∃ x' : Fin d → ℤ,
        appendVec w x' ∈
          ({z : Fin ((1 + d) + d) → ℤ | (fun j => evalAff (projWalk1 j) z) ∈ walkSet q'} ∩
           {z : Fin ((1 + d) + d) → ℤ | (fun j => evalAff (projPair j) z) ∈ lexLtSet q' q} ∩
           {z : Fin ((1 + d) + d) → ℤ | (fun j => evalAff (projPair j) z) ∈ conjSet q' q})}
  let minWalkSet : Q → Set (Fin (1 + d) → ℤ) := fun q => walkSet q \ betterExists q
  have hminWalkSet_poly : ∀ q : Q, IsPoly (minWalkSet q) := by
    intro q
    refine isPoly_diff (hwalkSet_poly q) (isPoly_biUnion _ _ fun q' _ => ?_)
    apply isPoly_exists_vec d
    exact isPoly_inter
      (isPoly_inter
        (isPoly_preimage_aff projWalk1 (hwalkSet_poly q'))
        (isPoly_preimage_aff projPair (hlexLtSet_poly q' q)))
      (isPoly_preimage_aff projPair (hconjSet_poly q' q))
  have hprojWalk1_eq : ∀ (n : ℕ) (x x' : Fin d → ℤ),
      (fun j => evalAff (projWalk1 j) (appendVec (appendVec (fun _ : Fin 1 => (n : ℤ)) x) x')) =
        appendVec (fun _ : Fin 1 => (n : ℤ)) x' := by
    intro n x x'
    ext j
    induction j using Fin.addCases with
    | left i0 =>
      have hi0 : i0 = 0 := Subsingleton.elim _ _
      subst hi0
      dsimp only [projWalk1]
      rw [Fin.addCases_left, evalAff_var, appendVec_left, appendVec_left, appendVec_left]
    | right i =>
      dsimp only [projWalk1]
      rw [Fin.addCases_right, evalAff_var, appendVec_right, appendVec_right]
  have hprojPair_eq : ∀ (n : ℕ) (x x' : Fin d → ℤ),
      (fun j => evalAff (projPair j) (appendVec (appendVec (fun _ : Fin 1 => (n : ℤ)) x) x')) =
        appendVec x' x := by
    intro n x x'
    ext j
    induction j using Fin.addCases with
    | left i =>
      dsimp only [projPair]
      rw [Fin.addCases_left, evalAff_var, appendVec_right, appendVec_left]
    | right i =>
      dsimp only [projPair]
      rw [Fin.addCases_right, evalAff_var, appendVec_left, appendVec_right, appendVec_right]
  have hminWalk_bnd : ∀ (q : Q) (n : ℕ) (x : Fin d → ℕ),
      appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ minWalkSet q →
        ∀ i : Fin d, x i ≤ n := by
    intro q n x hx i
    have hwalk := (hwalkSet_iff q n (fun j => (x j : ℤ))).mp hx.1
    obtain ⟨_, l, hl_len, _, hl_cnt⟩ := hwalk
    have hxi : x i = walkCounts A 1 l (equivE.symm i) := Int.ofNat.inj (hl_cnt i).symm
    have hle_sum : walkCounts A 1 l (equivE.symm i) ≤ ∑ e : E, walkCounts A 1 l e :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [sum_walkCounts] at hle_sum
    omega
  -- Step 5: Bijection between ⨆ q : Q, MinNat n q and reachable conjugacy classes of length ≤ n
  let classOf : Q → (Fin d → ℕ) → ConjClasses G := fun q x =>
    ConjClasses.mk (((evalZVec a (fun i => (x i : ℤ)) : A) : G) * secMap A q)
  let MinNat : ℕ → Q → Set (Fin d → ℕ) := fun n q =>
    {x | appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ minWalkSet q}
  have hMinNat_iff : ∀ (n : ℕ) (q : Q) (x : Fin d → ℕ),
      x ∈ MinNat n q ↔
        appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x i : ℤ)) ∈ walkSet q ∧
          ∀ (q' : Q) (x' : Fin d → ℕ),
            appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x' i : ℤ)) ∈ walkSet q' →
            pairLexLt equivQ (q', fun i => (x' i : ℤ)) (q, fun i => (x i : ℤ)) →
            classOf q' x' ≠ classOf q x := by
    intro n q x
    dsimp only [MinNat, minWalkSet, betterExists]
    rw [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion₂]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hno q' x' hx'_walk hlex hcls
      apply hno
      refine ⟨q', Finset.mem_univ q', ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun i => (x' i : ℤ), ?_⟩
      rw [hprojWalk1_eq, hprojPair_eq]
      have hconj : IsConj (((evalZVec a (fun i => (x' i : ℤ)) : A) : G) * secMap A q')
          (((evalZVec a (fun i => (x i : ℤ)) : A) : G) * secMap A q) :=
        ConjClasses.mk_eq_mk_iff_isConj.mp hcls
      exact ⟨⟨hx'_walk, (hlexLtSet_iff _ _ _ _).mpr hlex⟩, (hconjSet_iff _ _ _ _).mpr hconj⟩
    · rintro hall ⟨q', -, hz'⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff] at hz'
      obtain ⟨z', hz'⟩ := hz'
      rw [hprojWalk1_eq, hprojPair_eq] at hz'
      have hz'_nonneg : ∀ i : Fin d, 0 ≤ z' i := ((hwalkSet_iff q' n z').mp hz'.1.1).1
      let x' : Fin d → ℕ := fun i => (z' i).toNat
      have hx'_eq : (fun i => (x' i : ℤ)) = z' := by
        ext i; exact Int.toNat_of_nonneg (hz'_nonneg i)
      rw [← hx'_eq] at hz'
      have hconj := (hconjSet_iff _ _ _ _).mp hz'.2
      exact hall q' x' hz'.1.1 ((hlexLtSet_iff _ _ _ _).mp hz'.1.2)
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
  have hMinNat_finite : ∀ (n : ℕ) (q : Q), (MinNat n q).Finite := by
    intro n q
    refine (Finset.finite_toSet
      (Fintype.piFinset fun _ : Fin d => Finset.range (n + 1))).subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hminWalk_bnd q n x hx i)
  have hclassOf_injOn : ∀ (n : ℕ) (q : Q), Set.InjOn (classOf q) (MinNat n q) := by
    intro n q x₁ hx₁ x₂ hx₂ hcls
    have hm₁ := (hMinNat_iff n q x₁).mp hx₁
    have hm₂ := (hMinNat_iff n q x₂).mp hx₂
    rcases pairLexLt_trichotomy equivQ (q, fun i => (x₁ i : ℤ)) (q, fun i => (x₂ i : ℤ)) with
      hlt | heq | hgt
    · exact absurd hcls (hm₂.2 q x₁ hm₁.1 hlt)
    · ext i
      exact Int.ofNat.inj (congrFun (Prod.mk.inj heq).2 i)
    · exact absurd hcls.symm (hm₁.2 q x₂ hm₂.1 hgt)
  have hclassOf_disj : ∀ (n : ℕ) {q₁ q₂ : Q}, q₁ ≠ q₂ →
      Disjoint (classOf q₁ '' MinNat n q₁) (classOf q₂ '' MinNat n q₂) := by
    intro n q₁ q₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hcls⟩
    have hm₁ := (hMinNat_iff n q₁ x₁).mp hx₁
    have hm₂ := (hMinNat_iff n q₂ x₂).mp hx₂
    rcases pairLexLt_trichotomy equivQ (q₁, fun i => (x₁ i : ℤ)) (q₂, fun i => (x₂ i : ℤ)) with
      hlt | heq | hgt
    · exact hm₂.2 q₁ x₁ hm₁.1 hlt hcls.symm
    · exact hne (Prod.mk.inj heq).1
    · exact hm₁.2 q₂ x₂ hm₂.1 hgt hcls
  have hbiUnion_eq : ∀ n : ℕ,
      (⋃ q ∈ (Finset.univ : Finset Q), classOf q '' MinNat n q) =
        {c : ConjClasses G | ∃ l : List G, l.length ≤ n ∧ (∀ g ∈ l, g ∈ S) ∧
          ConjClasses.mk l.prod = c} := by
    intro n
    ext c
    rw [Set.mem_iUnion₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, -, hc_img⟩
      obtain ⟨x, hx, rfl⟩ := (Set.mem_image _ _ _).mp hc_img
      have hwalk := (hwalkSet_iff q n (fun i => (x i : ℤ))).mp hx.1
      obtain ⟨_, l, hl_len, hl_end, hl_cnt⟩ := hwalk
      refine ⟨l.map Subtype.val, by simpa using hl_len, ?_, ?_⟩
      · intro g hg
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
        exact s.2
      · have htele := telescoping_prod A hcommA enumE hnodupE hfullE 1 l
        rw [hl_end, secMap_one, one_mul] at htele
        have hvec_eq : (fun i => (x i : ℤ)) = fun i => (walkCounts A 1 l (equivE.symm i) : ℤ) := by
          ext i; exact (hl_cnt i).symm
        dsimp [classOf]
        rw [hvec_eq, evalZVec_eq_prodPowList (schreierLabel A) (walkCounts A 1 l) equivE.symm, htele]
    · rintro ⟨l_G, hl_len, hl_S, rfl⟩
      let l : List ↥S := subtypeListOfMem l_G hl_S
      have hl_val : (l.map Subtype.val).prod = l_G.prod := by
        rw [map_val_subtypeListOfMem]
      have hl_len' : l.length ≤ n := by
        rwa [length_subtypeListOfMem]
      let q₁ : Q := walkEnd A 1 l
      let x₁ : Fin d → ℕ := fun i => walkCounts A 1 l (equivE.symm i)
      have hx₁_walk : appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (x₁ i : ℤ)) ∈ walkSet q₁ :=
        (hwalkSet_iff q₁ n (fun i => (x₁ i : ℤ))).mpr
          ⟨fun _ => Nat.cast_nonneg _, l, hl_len', rfl, fun _ => rfl⟩
      have hx₁_cls : classOf q₁ x₁ = ConjClasses.mk l_G.prod := by
        have htele := telescoping_prod A hcommA enumE hnodupE hfullE 1 l
        rw [secMap_one, one_mul, hl_val] at htele
        dsimp [classOf, x₁, q₁]
        rw [evalZVec_eq_prodPowList (schreierLabel A) (walkCounts A 1 l) equivE.symm, htele]
      let candFinset : Finset (Q × (Fin d → ℕ)) :=
        ((Finset.univ : Finset Q) ×ˢ
          Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1))).filter
          fun p =>
            appendVec (fun _ : Fin 1 => (n : ℤ)) (fun i => (p.2 i : ℤ)) ∈ walkSet p.1 ∧
            classOf p.1 p.2 = ConjClasses.mk l_G.prod
      have hcand_ne : candFinset.Nonempty := by
        refine ⟨(q₁, x₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
          hx₁_walk, hx₁_cls⟩⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        have hle_sum : walkCounts A 1 l (equivE.symm i) ≤ ∑ e : E, walkCounts A 1 l e :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [sum_walkCounts] at hle_sum
        dsimp [x₁]; omega
      let relNat : (Q × (Fin d → ℕ)) → (Q × (Fin d → ℕ)) → Prop := fun p₁ p₂ =>
        pairLexLt equivQ (p₁.1, fun i => (p₁.2 i : ℤ)) (p₂.1, fun i => (p₂.2 i : ℤ))
      obtain ⟨⟨q₀, x₀⟩, hq₀_mem, hq₀_min⟩ := exists_min_of_irrefl_trans relNat
        (fun p => pairLexLt_irrefl equivQ _)
        (fun _ _ _ h1 h2 => pairLexLt_trans equivQ h1 h2)
        candFinset hcand_ne
      have hq₀_prop := (Finset.mem_filter.mp hq₀_mem).2
      refine ⟨q₀, Finset.mem_univ q₀, (Set.mem_image _ _ _).mpr ⟨x₀,
        (hMinNat_iff n q₀ x₀).mpr ⟨hq₀_prop.1, fun q' x' hx'_w hlex hcls_eq => ?_⟩,
        hq₀_prop.2⟩⟩
      apply hq₀_min (q', x')
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
          hx'_w, hcls_eq.trans hq₀_prop.2⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        obtain ⟨_, l', hl'_len, _, hl'_cnt⟩ := (hwalkSet_iff q' n (fun j => (x' j : ℤ))).mp hx'_w
        have hxi : x' i = walkCounts A 1 l' (equivE.symm i) := Int.ofNat.inj (hl'_cnt i).symm
        have hle_sum : walkCounts A 1 l' (equivE.symm i) ≤ ∑ e : E, walkCounts A 1 l' e :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        rw [sum_walkCounts] at hle_sum
        dsimp only
        rw [hxi]
        omega
      · exact hlex
  -- Step 6: Express conjugacyGrowth S as finite sum over q ∈ Q of rational series
  have hSeriesEq : conjugacyGrowth S =
      ∑ q ∈ (Finset.univ : Finset Q),
        PowerSeries.mk fun n : ℕ => ((Set.ncard (MinNat n q) : ℕ) : ℚ) := by
    ext n
    rw [coeff_conjugacyGrowth, map_sum]
    simp only [PowerSeries.coeff_mk]
    let minFin : Q → Finset (Fin d → ℕ) := fun q => (hMinNat_finite n q).toFinset
    let reachFin : Finset (ConjClasses G) :=
      (Finset.univ : Finset Q).biUnion fun q => (minFin q).image (classOf q)
    have hreach_coe : (reachFin : Set (ConjClasses G)) =
        {c : ConjClasses G | ∃ l : List G, l.length ≤ n ∧ (∀ g ∈ l, g ∈ S) ∧
          ConjClasses.mk l.prod = c} := by
      rw [← hbiUnion_eq n]
      ext c
      rw [Finset.mem_coe, Finset.mem_biUnion, Set.mem_iUnion₂]
      constructor
      · rintro ⟨q, hq, hc⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨q, hq, (Set.mem_image _ _ _).mpr ⟨x, (hMinNat_finite n q).mem_toFinset.mp hx, rfl⟩⟩
      · rintro ⟨q, hq, hc⟩
        obtain ⟨x, hx, rfl⟩ := (Set.mem_image _ _ _).mp hc
        exact ⟨q, hq, Finset.mem_image.mpr ⟨x, (hMinNat_finite n q).mem_toFinset.mpr hx, rfl⟩⟩
    rw [← hreach_coe, Set.ncard_coe_finset]
    have hcard_union : reachFin.card =
        ∑ q ∈ (Finset.univ : Finset Q), ((minFin q).image (classOf q)).card := by
      apply Finset.card_biUnion
      intro q₁ _ q₂ _ hne
      change Disjoint ((minFin q₁).image (classOf q₁)) ((minFin q₂).image (classOf q₂))
      rw [← Finset.disjoint_coe, Finset.coe_image, Finset.coe_image]
      simp only [minFin, Set.Finite.coe_toFinset]
      exact hclassOf_disj n hne
    rw [hcard_union, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hinj : Set.InjOn (classOf q) (minFin q : Set (Fin d → ℕ)) := by
      simpa only [minFin, Set.Finite.coe_toFinset] using hclassOf_injOn n q
    rw [Finset.card_image_of_injOn hinj]
    have hncard_min : Set.ncard (MinNat n q) = (minFin q).card := by
      rw [← (hMinNat_finite n q).coe_toFinset, Set.ncard_coe_finset]
    rw [hncard_min]
  rw [hSeriesEq]
  exact rationalSeries_sum Finset.univ _ fun q _ =>
    rationalSeries_count_bounded_poly d (minWalkSet q) (hminWalkSet_poly q) (hminWalk_bnd q)
