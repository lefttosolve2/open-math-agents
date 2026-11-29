import OMAStatements.S_arxiv_2608_27425

namespace OMA.S_arxiv_2608_27425

open Finset
open Relation

variable {v e n f : ℕ} {D : Diagram v e} {w : Fin e → ℕ}

private abbrev Labels (n e : ℕ) := Fin n → Fin e → ℤ
private abbrev Reach (s t : D.Stranding n w) := ReflTransGen Reversal s t

private theorem boundary_sub (u z : Fin e → ℤ) (x : Fin v) :
    D.boundary (fun a => u a - z a) x = D.boundary u x - D.boundary z x := by
  simp [Diagram.boundary, mul_sub, sum_sub_distrib]

private theorem sign_cases (x : Fin v) (a : Fin e) :
    D.sign x a = -1 ∨ D.sign x a = 0 ∨ D.sign x a = 1 := by
  unfold Diagram.sign
  split <;> split <;> decide

private theorem sign_mem (x : Fin v) (a : Fin e) (h : D.sign x a ≠ 0) :
    D.tail a = some x ∨ D.head a = some x := by
  by_contra hn
  push Not at hn
  exact h (by simp [Diagram.sign, hn.1, hn.2])

private noncomputable def exchange (s : Labels n e) (i j : Fin n)
    (P : Fin e → Prop) : Labels n e := by
  classical
  exact fun k a => if P a then s (Equiv.swap i j k) a else s k a

private theorem exchange_apply (s : Labels n e) (i j : Fin n)
    (P : Fin e → Prop) (k : Fin n) (a : Fin e) :
    exchange s i j P k a = @ite ℤ (P a) (Classical.propDecidable _) (s (Equiv.swap i j k) a) (s k a) := by
  classical
  rfl

private theorem swap_inactive (s : Labels n e) (i j k : Fin n) (a : Fin e)
    (h : s i a = s j a) : s (Equiv.swap i j k) a = s k a := by
  by_cases hi : k = i
  · subst k
    simpa using h.symm
  by_cases hj : k = j
  · subst k
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem exchange_active (s : Labels n e) (i j : Fin n)
    (P : Fin e → Prop) (a : Fin e) :
    exchange s i j P i a ≠ exchange s i j P j a ↔ s i a ≠ s j a := by
  classical
  by_cases h : P a <;> simp [exchange_apply, h, ne_comm]

private theorem component_active (s : Labels n e) (i j : Fin n) {a b : Fin e}
    (h : D.StrandComponent s i j a b) (ha : s i a ≠ s j a) : s i b ≠ s j b := by
  cases h with
  | refl => exact ha
  | tail _ hb => exact hb.2.2

private theorem component_mono (s : Labels n e) (i j : Fin n) {a b : Fin e}
    (P : Fin e → Prop)
    (hP : ∀ r t, D.Adjacent r t → s i r ≠ s j r → s i t ≠ s j t → P r → P t)
    (hab : D.StrandComponent s i j a b) (ha : P a) : P b := by
  induction hab with
  | refl => exact ha
  | tail _ hstep ih => exact hP _ _ hstep.1 hstep.2.1 hstep.2.2 ih

private theorem component_closed (s : Labels n e) (i j : Fin n) (a r t : Fin e)
    (hrt : D.Adjacent r t) (hr : s i r ≠ s j r) (ht : s i t ≠ s j t)
    (har : D.StrandComponent s i j a r) : D.StrandComponent s i j a t :=
  har.tail ⟨hrt, hr, ht⟩

private theorem component_exchange (s : Labels n e) (i j : Fin n)
    (P : Fin e → Prop) (a b : Fin e) :
    D.StrandComponent (exchange s i j P) i j a b ↔ D.StrandComponent s i j a b := by
  constructor <;> apply ReflTransGen.mono
  · intro _ _ h
    exact ⟨h.1, (exchange_active ..).1 h.2.1, (exchange_active ..).1 h.2.2⟩
  · intro _ _ h
    exact ⟨h.1, (exchange_active ..).2 h.2.1, (exchange_active ..).2 h.2.2⟩

private theorem exchange_valid (s : D.Stranding n w) (i j : Fin n)
    (P : Fin e → Prop)
    (hP : ∀ r t, D.Adjacent r t → s.val i r ≠ s.val j r →
      s.val i t ≠ s.val j t → P r → P t) : D.Valid w (exchange s.val i j P) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k a
    rw [exchange_apply]
    split <;> exact s.property.1 _ _
  · intro a
    by_cases h : P a
    · simp only [exchange_apply, if_pos h]
      rw [Fintype.sum_equiv (Equiv.swap i j) _ (fun k => s.val k a) (by intro; rfl)]
      exact s.property.2.1 a
    · simpa only [exchange_apply, if_neg h] using s.property.2.1 a
  · intro k l x hx
    by_cases h : ∃ a, D.sign x a ≠ 0 ∧ s.val i a ≠ s.val j a ∧ P a
    · obtain ⟨a, ha, hact, hpa⟩ := h
      have he (m : Fin n) (b : Fin e) :
          D.sign x b * exchange s.val i j P m b =
            D.sign x b * s.val (Equiv.swap i j m) b := by
        by_cases hb : D.sign x b = 0
        · simp [hb]
        by_cases hab : s.val i b = s.val j b
        · simp [exchange_apply, swap_inactive s.val i j m b hab]
        have hpb := hP a b ⟨x, hx, ha, hb⟩ hact hab hpa
        simp [exchange_apply, hpb]
      simp only [Diagram.boundary, mul_sub, sum_sub_distrib]
      rw [sum_congr rfl (fun b _ => he k b), sum_congr rfl (fun b _ => he l b)]
      simpa only [Diagram.boundary, mul_sub, sum_sub_distrib] using
        s.property.2.2 (Equiv.swap i j k) (Equiv.swap i j l) x hx
    · have he (m : Fin n) (b : Fin e) :
          D.sign x b * exchange s.val i j P m b = D.sign x b * s.val m b := by
        by_cases hb : D.sign x b = 0
        · simp [hb]
        by_cases hab : s.val i b = s.val j b
        · simp [exchange_apply, swap_inactive s.val i j m b hab]
        have hpb : ¬ P b := fun hp => h ⟨b, hb, hab, hp⟩
        simp [exchange_apply, hpb]
      simp only [Diagram.boundary, mul_sub, sum_sub_distrib]
      rw [sum_congr rfl (fun b _ => he k b), sum_congr rfl (fun b _ => he l b)]
      simpa only [Diagram.boundary, mul_sub, sum_sub_distrib] using s.property.2.2 k l x hx

private theorem exchange_reach (s : D.Stranding n w) (i j : Fin n) (hij : i < j)
    (R : Finset (Fin e))
    (hR : ∀ a ∈ R, s.val i a ≠ s.val j a)
    (hc : ∀ a b, D.Adjacent a b → s.val i a ≠ s.val j a →
      s.val i b ≠ s.val j b → a ∈ R → b ∈ R) :
    Reach s ⟨exchange s.val i j (· ∈ R), exchange_valid s i j _ hc⟩ := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases he : R = ∅
    · subst R
      have hs : (⟨exchange s.val i j (· ∈ (∅ : Finset (Fin e))), exchange_valid s i j _ hc⟩ :
          D.Stranding n w) = s := by
        apply Subtype.ext
        funext k b
        simp [exchange_apply]
      rw [hs]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      let C := univ.filter (D.StrandComponent s.val i j a)
      have hCa : a ∈ C := by simp [C, Diagram.StrandComponent, ReflTransGen.refl]
      have hCR : C ⊆ R := by
        intro b hb
        exact component_mono s.val i j _ hc (mem_filter.mp hb).2 ha
      let R' := R \ C
      have hsub : R' ⊂ R := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro heq
        have hh : a ∈ R' := heq.symm ▸ ha
        exact (mem_sdiff.mp hh).2 hCa
      have hc' : ∀ r t, D.Adjacent r t → s.val i r ≠ s.val j r →
          s.val i t ≠ s.val j t → r ∈ R' → t ∈ R' := by
        intro r t hrt hr ht hrr
        obtain ⟨hrr, hrC⟩ := mem_sdiff.mp hrr
        refine mem_sdiff.mpr ⟨hc r t hrt hr ht hrr, ?_⟩
        intro htC
        have htr : D.Adjacent t r := by
          obtain ⟨x, hx, har, hat⟩ := hrt
          exact ⟨x, hx, hat, har⟩
        exact hrC (mem_filter.mpr ⟨mem_univ _, component_closed _ _ _ _ _ _ htr ht hr
          (mem_filter.mp htC).2⟩)
      let u : D.Stranding n w :=
        ⟨exchange s.val i j (· ∈ R'), exchange_valid s i j _ hc'⟩
      have hu : Reach s u := ih R' hsub (fun r hr => hR r (mem_sdiff.mp hr).1) hc'
      refine hu.tail ⟨i, j, a, hij, (exchange_active ..).2 (hR a ha), ?_⟩
      intro k b
      change exchange s.val i j (· ∈ R) k b =
        if D.StrandComponent (exchange s.val i j (· ∈ R')) i j a b then
          exchange s.val i j (· ∈ R') (Equiv.swap i j k) b
        else exchange s.val i j (· ∈ R') k b
      rw [component_exchange]
      by_cases hb : D.StrandComponent s.val i j a b
      · have hbC : b ∈ C := mem_filter.mpr ⟨mem_univ _, hb⟩
        have hbR' : b ∉ R' := fun hh => (mem_sdiff.mp hh).2 hbC
        simp [exchange_apply, hb, hbR', hCR hbC]
      · have hbC : b ∉ C := fun hh => hb (mem_filter.mp hh).2
        simp [exchange_apply, hb, R', hbC]

private theorem two_of_nonempty_zero_sum (A : Finset (Fin e)) {g : Fin e → ℤ}
    {a : Fin e} (ha : a ∈ A) (hna : g a ≠ 0) (hs : ∑ b ∈ A, g b = 0) : 2 ≤ A.card := by
  classical
  by_contra! h
  have hcard : A.card = 1 := by
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard
  have hab : a = b := by simpa using ha
  subst b
  exact hna (by simpa using hs)

private theorem boundary_eq (s : D.Stranding n w) (i j : Fin n) (x : Fin v)
    (hx : D.interior x = true) : D.boundary (s.val i) x = D.boundary (s.val j) x := by
  have h := s.property.2.2 i j x hx
  rw [boundary_sub] at h
  omega

private theorem pair_reach (s t : D.Stranding n w) (i j : Fin n) (hij : i < j)
    (hoff : ∀ k, k ≠ i → k ≠ j → t.val k = s.val k)
    (hsum : ∀ a, t.val i a + t.val j a = s.val i a + s.val j a)
    (hdelta : D.Circulation (fun a => t.val i a - s.val i a)) : Reach s t := by
  classical
  let R := univ.filter fun a => t.val i a ≠ s.val i a
  have hs (a : Fin e) : a ∈ R ↔ t.val i a ≠ s.val i a := by simp [R]
  have hex (k : Fin n) (a : Fin e) :
      t.val k a = exchange s.val i j (· ∈ R) k a := by
    have hi := s.property.1 i a
    have hj := s.property.1 j a
    have hti := t.property.1 i a
    have htj := t.property.1 j a
    have he := hsum a
    rw [exchange_apply]
    by_cases hk : k = i
    · subst k
      by_cases h : a ∈ R
      · have h' := (hs a).1 h
        simp only [h, if_true, Equiv.swap_apply_left]
        omega
      · simpa [h] using not_ne_iff.mp (mt (hs a).2 h)
    by_cases hl : k = j
    · subst k
      by_cases h : a ∈ R
      · have h' := (hs a).1 h
        simp only [h, if_true, Equiv.swap_apply_right]
        omega
      · have h' := not_ne_iff.mp (mt (hs a).2 h)
        simp only [h, if_false]
        omega
    · simp [Equiv.swap_apply_of_ne_of_ne hk hl, hoff k hk hl]
  have hR (a : Fin e) (ha : a ∈ R) : s.val i a ≠ s.val j a := by
    have he := hex i a
    simp only [exchange_apply, ha, if_true, Equiv.swap_apply_left] at he
    exact fun h => (hs a).1 ha (he.trans h.symm)
  have hc : ∀ a b, D.Adjacent a b → s.val i a ≠ s.val j a →
        s.val i b ≠ s.val j b → a ∈ R → b ∈ R := by
    intro a b hab ha hb haR
    by_contra hbR
    obtain ⟨x, hx, hxa, hxb⟩ := hab
    let incident := univ.filter fun c => D.tail c = some x ∨ D.head c = some x
    let active := incident.filter fun c => D.sign x c ≠ 0 ∧ s.val i c ≠ s.val j c
    let A := active.filter (· ∈ R)
    let B := active.filter (· ∉ R)
    let g := fun c => D.sign x c * (s.val i c - s.val j c)
    have g_ne (c : Fin e) (hc : c ∈ active) : g c ≠ 0 :=
      mul_ne_zero (mem_filter.mp hc).2.1 (sub_ne_zero.mpr (mem_filter.mp hc).2.2)
    have haAct : a ∈ active := by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, sign_mem x a hxa⟩, hxa, ha⟩
    have hbAct : b ∈ active := by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, sign_mem x b hxb⟩, hxb, hb⟩
    have g_off (c : Fin e) (hc : c ∉ active) : g c = 0 := by
      by_cases hsg : D.sign x c = 0
      · simp [g, hsg]
      have hcc : s.val i c = s.val j c := by
        by_contra hn
        exact hc (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, sign_mem x c hsg⟩, hsg, hn⟩)
      simp [g, hcc]
    have htotal : ∑ c ∈ active, g c = 0 := by
      rw [sum_subset (subset_univ _) (fun c _ => g_off c)]
      exact s.property.2.2 i j x hx
    have haSum : ∑ c ∈ A, g c = 0 := by
      have he (c : Fin e) :
          D.sign x c * (t.val i c - s.val i c) =
            -(if c ∈ A then g c else 0) := by
        by_cases hR' : c ∈ R
        · have he := hex i c
          simp only [exchange_apply, hR', if_true, Equiv.swap_apply_left] at he
          rw [he, show D.sign x c * (s.val j c - s.val i c) = -g c by
            simp only [g]; ring]
          by_cases hAct : c ∈ active
          · simp [A, hAct, hR']
          · simp [A, hAct, g_off c hAct]
        · have he : t.val i c = s.val i c := not_ne_iff.mp (mt (hs c).2 hR')
          simp [A, hR', he]
      have hz := hdelta x hx
      simp only [Diagram.boundary, he, sum_neg_distrib, neg_eq_zero] at hz
      rwa [← sum_filter, Finset.filter_mem_eq_inter, univ_inter] at hz
    have hbSum : ∑ c ∈ B, g c = 0 := by
      have h := Finset.sum_filter_add_sum_filter_not (s := active) (p := (· ∈ R)) g
      change (∑ c ∈ A, g c) + (∑ c ∈ B, g c) = ∑ c ∈ active, g c at h
      omega
    have hA := two_of_nonempty_zero_sum A (mem_filter.mpr ⟨haAct, haR⟩) (g_ne a haAct) haSum
    have hB := two_of_nonempty_zero_sum B (mem_filter.mpr ⟨hbAct, hbR⟩) (g_ne b hbAct) hbSum
    have hcard := Finset.card_filter_add_card_filter_not (s := active) (p := (· ∈ R))
    change A.card + B.card = active.card at hcard
    have hdeg : active.card ≤ 3 := by
      calc
        active.card ≤ incident.card := card_filter_le _ _
        _ = 3 := by simpa [incident, hx] using D.degree x
    omega
  have he := exchange_reach s i j hij R hR hc
  have eq : t = ⟨exchange s.val i j (· ∈ R), exchange_valid s i j _ hc⟩ :=
    Subtype.ext (funext fun k => funext (hex k))
  rwa [eq]


private theorem reversal_symm (s t : D.Stranding n w) (h : Reversal s t) : Reversal t s := by
  classical
  obtain ⟨i, j, a, hij, hact, he⟩ := h
  let P := D.StrandComponent s.val i j a
  have ht : t.val = exchange s.val i j P := by
    funext k b
    exact he k b
  refine ⟨i, j, a, hij, ?_, ?_⟩
  · rw [ht]
    exact (exchange_active ..).2 hact
  · intro k b
    rw [ht, component_exchange]
    by_cases hb : P b
    · simp [exchange_apply, hb, show D.StrandComponent s.val i j a b from hb]
    · simp [exchange_apply, hb, show ¬ D.StrandComponent s.val i j a b from hb]

private theorem reach_symm (s t : D.Stranding n w) (h : Reach s t) : Reach t s := by
  induction h with
  | refl => exact .refl
  | tail hst hstep ih =>
    exact (ReflTransGen.single (reversal_symm _ _ hstep)).trans ih

private theorem sum_pair_delta {i j : Fin n} (hij : i ≠ j)
    (u z : Fin n → ℤ) (hoff : ∀ k, k ≠ i → k ≠ j → u k = z k) :
    (∑ k, u k) - (∑ k, z k) = u i + u j - (z i + z j) := by
  classical
  let A : Finset (Fin n) := univ.erase i
  let B := A.erase j
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
  have hj : j ∈ A := by simp [A, hij.symm]
  have hB : ∑ k ∈ B, u k = ∑ k ∈ B, z k := by
    apply sum_congr rfl
    intro k hk
    exact hoff k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  have hu := sum_erase_add univ u hi
  have hz := sum_erase_add univ z hi
  have hu' := sum_erase_add A u hj
  have hz' := sum_erase_add A z hj
  change (∑ k ∈ A, u k) + u i = _ at hu
  change (∑ k ∈ A, z k) + z i = _ at hz
  change (∑ k ∈ B, u k) + u j = _ at hu'
  change (∑ k ∈ B, z k) + z j = _ at hz'
  omega

private abbrev Heights (n f : ℕ) := Fin n → Fin f → ℤ

private def gradient (P : HalfPlaneDual D f) (h : Fin f → ℤ) (a : Fin e) : ℤ :=
  h (P.right a) - h (P.left a)

private def labels (P : HalfPlaneDual D f) (base : Fin e → ℤ) (h : Heights n f) :
    Labels n e :=
  fun i a => base a + gradient P (h i) a

private abbrev Feasible (P : HalfPlaneDual D f) (base : Fin e → ℤ)
    (n : ℕ) (w : Fin e → ℕ) :=
  {h : Heights n f // (∀ i, h i P.exterior = 0) ∧ D.Valid w (labels P base h)}

private def asStranding (P : HalfPlaneDual D f) (base : Fin e → ℤ)
    (h : Feasible P base n w) : D.Stranding n w :=
  ⟨labels P base h.val, h.property.2⟩

private theorem grad_circ (P : HalfPlaneDual D f) (p : Fin f → ℤ)
    (hp : p P.exterior = 0) : D.Circulation (gradient P p) := by
  classical
  let u : {p : Fin f → ℤ // p P.exterior = 0} := ⟨p, hp⟩
  have hz := (P.gradients (gradient P p)).2
  apply hz
  refine ⟨u, (fun _ => rfl), ?_⟩
  intro q hq
  have hcir : D.Circulation (fun _ : Fin e => 0) := by
    intro x hx
    simp [Diagram.boundary]
  obtain ⟨c, hc, hu⟩ := (P.gradients (fun _ : Fin e => 0)).1 hcir
  let d : {p : Fin f → ℤ // p P.exterior = 0} :=
    ⟨fun x => q.val x - p x, by simp [q.property, hp]⟩
  let zz : {p : Fin f → ℤ // p P.exterior = 0} := ⟨fun _ => 0, rfl⟩
  have hd : d = c := hu d (by
    intro a
    have h := hq a
    change p (P.right a) - p (P.left a) = _ at h
    dsimp [d]
    omega)
  have hzz : zz = c := hu zz (by intro a; rfl)
  have hdz : d = zz := hd.trans hzz.symm
  apply Subtype.ext
  funext x
  have he := congrArg (fun t : {p : Fin f → ℤ // p P.exterior = 0} => t.val x) hdz
  change q.val x - p x = 0 at he
  change q.val x = p x
  omega

private theorem lift_stranding (P : HalfPlaneDual D f) (s t : D.Stranding n w) (k : Fin n) :
    ∃ h : Feasible P (s.val k) n w, asStranding P (s.val k) h = t := by
  have hc (i : Fin n) : D.Circulation (fun a => t.val i a - s.val k a) := by
    -- A valid labeling has the same per-color signed weight at each interior vertex.
    intro x hx
    have h (b : D.Stranding n w) (j : Fin n) :
        (n : ℤ) * D.boundary (b.val j) x = D.boundary (fun a => w a) x := by
      calc
        _ = ∑ i : Fin n, D.boundary (b.val i) x := by
          simp_rw [show ∀ i : Fin n, D.boundary (b.val i) x = D.boundary (b.val j) x
            from fun i => boundary_eq b i j x hx]
          simp
        _ = _ := by
          simp only [Diagram.boundary]
          rw [sum_comm]
          simp only [← mul_sum, b.property.2.1]
    have hn : 0 < (n : ℤ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
    rw [boundary_sub]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hn.ne' ((h t i).trans (h s k).symm))
  choose p hp using fun i => ((P.gradients _).1 (hc i)).exists
  have ht : labels P (s.val k) (fun i => (p i).val) = t.val := by
    funext i a
    have he := hp i a
    simp only [labels, gradient]
    omega
  exact ⟨⟨fun i => (p i).val, fun i => (p i).property, ht ▸ t.property⟩, Subtype.ext ht⟩

private def middle (u z : ℤ) : ℤ := (u + z) / 2
private def upper (u z : ℤ) : ℤ := u + z - middle u z

private def balance (h : Heights n f) (i j : Fin n) : Heights n f :=
  fun k x =>
    if k = i then middle (h i x) (h j x)
    else if k = j then upper (h i x) (h j x)
    else h k x

private theorem balance_valid (P : HalfPlaneDual D f) (base : Fin e → ℤ)
    (h : Feasible P base n w) {i j : Fin n} (hij : i < j) :
    (∀ k, balance h.val i j k P.exterior = 0) ∧
      D.Valid w (labels P base (balance h.val i j)) := by
  have hij' := hij.ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simp [balance, middle, upper, h.property.1]
  · intro k a
    by_cases hi : k = i
    · subst k
      have h₁ := h.property.2.1 i a
      have h₂ := h.property.2.1 j a
      simp only [labels, gradient, balance, eq_self, if_true, middle] at *
      omega
    by_cases hj : k = j
    · subst k
      have h₁ := h.property.2.1 i a
      have h₂ := h.property.2.1 j a
      simp only [labels, gradient, balance, if_neg hij'.symm, eq_self, if_true, upper, middle] at *
      omega
    · simpa only [labels, balance, gradient, if_neg hi, if_neg hj] using h.property.2.1 k a
  · intro a
    have hp := sum_pair_delta hij' (fun k => labels P base (balance h.val i j) k a)
      (fun k => labels P base h.val k a) (by
        intro k hi hj
        simp [labels, gradient, balance, hi, hj])
    have hz : labels P base (balance h.val i j) i a + labels P base
          (balance h.val i j) j a - (labels P base h.val i a + labels P base h.val j a) = 0 := by
      simp only [labels, gradient, balance, eq_self, if_true, if_neg hij'.symm, upper]
      ring
    exact (sub_eq_zero.mp (hp.trans hz)).trans (h.property.2.2.1 a)
  · intro k l
    have hd := grad_circ P (fun x => balance h.val i j k x - balance h.val i j l x)
      (by simp [balance, h.property.1, middle, upper])
    have he : (fun a => labels P base (balance h.val i j) k a -
          labels P base (balance h.val i j) l a) =
        gradient P (fun x => balance h.val i j k x - balance h.val i j l x) := by
      funext a
      simp only [labels, gradient]
      ring
    rwa [he]

private theorem balance_reach (P : HalfPlaneDual D f) (base : Fin e → ℤ)
    (h : Feasible P base n w) {i j : Fin n} (hij : i < j) :
    Reach (asStranding P base h)
      (asStranding P base ⟨balance h.val i j, balance_valid P base h hij⟩) := by
  apply pair_reach _ _ i j hij
  · intro k hi hj
    funext a
    simp [asStranding, labels, gradient, balance, hi, hj]
  · intro a
    simp only [asStranding, labels, gradient, balance, eq_self, if_true, if_neg hij.ne.symm, upper]
    ring
  · have hd := grad_circ P (fun x => middle (h.val i x) (h.val j x) - h.val i x)
      (by simp [h.property.1, middle])
    convert hd using 1
    funext a
    simp only [asStranding, labels, gradient, balance, eq_self, if_true]
    ring

private def cost (k : Fin n) (z : ℤ) : ℤ := (n : ℤ) * z ^ 2 - (k.val : ℤ) * z

private theorem cost_nonneg (k : Fin n) (z : ℤ) : 0 ≤ cost k z := by
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg _
  have hk : (k.val : ℤ) ≤ n := by exact_mod_cast k.isLt.le
  have hk0 : 0 ≤ (k.val : ℤ) := Int.natCast_nonneg _
  unfold cost
  by_cases hz : z ≤ 0
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hk0 hz).trans
      (mul_nonneg hn (sq_nonneg z)))
  · have h1 : 1 ≤ z := by omega
    calc
      0 ≤ ((n : ℤ) - k.val) * z := mul_nonneg (sub_nonneg.mpr hk) (by omega)
      _ ≤ _ := by
        have h := mul_nonneg hn (mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z - 1 by omega))
        nlinarith

private theorem pair_cost {i j : Fin n} (hij : i < j) (a b : ℤ) :
    cost i (middle a b) + cost j (upper a b) ≤ cost i a + cost j b ∧
      ((¬ (a ≤ b ∧ b ≤ a + 1)) →
        cost i (middle a b) + cost j (upper a b) < cost i a + cost j b) := by
  let l := middle a b
  let u := upper a b
  let d := a - l
  have hlu : 0 ≤ u - l ∧ u - l ≤ 1 := by
    dsimp [u, l, upper, middle]
    omega
  have hb : b = u - d := by simp [d, u, l, upper]
  have ha : a = l + d := by simp [d]
  have hij0 : 0 < (j.val : ℤ) - i.val := by exact sub_pos.mpr (by exact_mod_cast hij)
  have hjn : (j.val : ℤ) - i.val < n := by
    have hjlt : (j.val : ℤ) < n := by exact_mod_cast j.isLt
    omega
  have hn : 0 < (n : ℤ) := hij0.trans hjn
  have hf : cost i a + cost j b - (cost i l + cost j u) =
      d * (2 * (n : ℤ) * (d - (u - l)) + ((j.val : ℤ) - i.val)) := by
    unfold cost
    rw [ha, hb]
    ring
  have hf' : d = 0 ∨ 0 < d * (2 * (n : ℤ) * (d - (u - l)) + ((j.val : ℤ) - i.val)) := by
    by_cases hd : d = 0
    · exact .inl hd
    right
    by_cases hp : 0 < d
    · apply mul_pos hp
      have h1 : 0 ≤ d - (u - l) := by omega
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) h1) hij0
    · apply mul_pos_of_neg_of_neg (by omega)
      have hm : d - (u - l) ≤ -1 := by omega
      have ht : 2 * (n : ℤ) * (d - (u - l)) ≤ 2 * (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      linarith
  change cost i l + cost j u ≤ cost i a + cost j b ∧
    (¬ (a ≤ b ∧ b ≤ a + 1) → cost i l + cost j u < cost i a + cost j b)
  rcases hf' with hd | hd
  · have horder : a ≤ b ∧ b ≤ a + 1 := by omega
    rw [hd, zero_mul] at hf
    exact ⟨by omega, fun h => (h horder).elim⟩
  · exact ⟨by omega, fun _ => by omega⟩

private def score (h : Heights n f) : ℤ := ∑ x, ∑ i, cost i (h i x)

private theorem score_nonneg (h : Heights n f) : 0 ≤ score h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_nonneg _ _

private theorem balance_score (h : Heights n f) {i j : Fin n} (hij : i < j)
    (x : Fin f) (hx : ¬ (h i x ≤ h j x ∧ h j x ≤ h i x + 1)) :
    score (balance h i j) < score h := by
  have hh (y : Fin f) :
      (∑ k, cost k (balance h i j k y)) - (∑ k, cost k (h k y)) =
        cost i (middle (h i y) (h j y)) + cost j (upper (h i y) (h j y)) -
          (cost i (h i y) + cost j (h j y)) := by
    simpa [balance, hij.ne.symm] using
      sum_pair_delta hij.ne (fun k => cost k (balance h i j k y)) (fun k => cost k (h k y))
        (by intro k hi hj; simp [balance, hi, hj])
  apply sum_lt_sum
  · intro y hy
    have hp := (pair_cost hij (h i y) (h j y)).1
    have he := hh y
    omega
  · exact ⟨x, mem_univ _, by
      have hp := (pair_cost hij (h i x) (h j x)).2 hx
      have he := hh x
      omega⟩

private def OrderedHeights (h : Heights n f) : Prop :=
  ∀ (i j : Fin n), i < j → ∀ x, h i x ≤ h j x ∧ h j x ≤ h i x + 1

private theorem exists_ordered (P : HalfPlaneDual D f) (base : Fin e → ℤ)
    (h : Feasible P base n w) :
    ∃ q : Feasible P base n w, Reach (asStranding P base h) (asStranding P base q) ∧
      OrderedHeights q.val := by
  classical
  let Meets (m : ℕ) := ∃ q : Feasible P base n w,
    Reach (asStranding P base h) (asStranding P base q) ∧ (score q.val).toNat = m
  have he : ∃ m, Meets m := ⟨_, h, .refl, rfl⟩
  obtain ⟨q, hq, hscore⟩ := Nat.find_spec he
  refine ⟨q, hq, ?_⟩
  intro i j hij x
  by_contra hn
  let q' : Feasible P base n w := ⟨balance q.val i j, balance_valid P base q hij⟩
  have hq' : Reach (asStranding P base h) (asStranding P base q') :=
    hq.trans (balance_reach P base q hij)
  have hmin := Nat.find_min' he (show Meets (score q'.val).toNat from ⟨q', hq', rfl⟩)
  have hlt := balance_score q.val hij x hn
  have hq0 := score_nonneg q'.val
  have hq1 := score_nonneg q.val
  change score q'.val < score q.val at hlt
  omega

private theorem same_totals (P : HalfPlaneDual D f) (base : Fin e → ℤ)
    (p q : Feasible P base n w) (x : Fin f) : ∑ i, p.val i x = ∑ i, q.val i x := by
  let z : {p : Fin f → ℤ // p P.exterior = 0} :=
    ⟨fun x => (∑ i, p.val i x) - (∑ i, q.val i x), by simp [p.property.1, q.property.1]⟩
  let zz : {p : Fin f → ℤ // p P.exterior = 0} := ⟨fun _ => 0, rfl⟩
  have hc : D.Circulation (fun _ : Fin e => 0) := by
    intro x hx
    simp [Diagram.boundary]
  obtain ⟨y, _, hy⟩ := (P.gradients (fun _ : Fin e => 0)).1 hc
  have hzz : zz = y := hy zz (by intro a; rfl)
  have hz : z = y := hy z (by
    intro a
    have hp := p.property.2.2.1 a
    have hq := q.property.2.2.1 a
    dsimp [z]
    simp only [labels, gradient, sum_add_distrib, sum_sub_distrib] at hp hq
    omega)
  have he := congrArg (fun u : {p : Fin f → ℤ // p P.exterior = 0} => u.val x) (hz.trans hzz.symm)
  change (∑ i, p.val i x) - (∑ i, q.val i x) = 0 at he
  omega

private theorem ordered_unique (p q : Heights n f) (hp : OrderedHeights p)
    (hq : OrderedHeights q) (ht : ∀ x, ∑ i, p i x = ∑ i, q i x) : p = q := by
  have hle (s t : Heights n f) (hs : OrderedHeights s) (ht' : OrderedHeights t)
      (hsum : ∀ x, ∑ i, s i x = ∑ i, t i x) (i : Fin n) (x : Fin f) :
      t i x ≤ s i x := by
    by_contra! hn
    have hall (j : Fin n) : s j x ≤ t j x := by
      rcases lt_trichotomy j i with h | rfl | h
      · have hs' := hs j i h x
        have ht'' := ht' j i h x
        omega
      · omega
      · have hs' := hs i j h x
        have ht'' := ht' i j h x
        omega
    have hlt : ∑ j, s j x < ∑ j, t j x :=
      sum_lt_sum (fun j _ => hall j) ⟨i, mem_univ _, hn⟩
    exact (ne_of_lt hlt) (hsum x)
  funext i x
  exact le_antisymm (hle q p hq hp (fun x => (ht x).symm) i x) (hle p q hp hq ht i x)

/-- Balance in each reachable class and compare the two balanced representatives. -/
theorem connected :
    ∀ (n v e : ℕ), 2 ≤ n → ∀ (D : Diagram v e) (w : Fin e → ℕ),
      D.HalfPlane → D.WebWeights n w →
      ∀ s t : D.Stranding n w, ReflTransGen Reversal s t := by
  intro n v e hn D w hplane _ s t
  obtain ⟨f, ⟨P⟩⟩ := hplane
  let k : Fin n := ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := lift_stranding P s s k
  obtain ⟨q, hq⟩ := lift_stranding P s t k
  obtain ⟨p', hpp, hpo⟩ := exists_ordered P _ p
  obtain ⟨q', hqq, hqo⟩ := exists_ordered P _ q
  have he : p' = q' := Subtype.ext (ordered_unique p'.val q'.val hpo hqo (same_totals P _ p' q'))
  rw [he, hp] at hpp
  rw [hq] at hqq
  exact hpp.trans (reach_symm _ _ hqq)

end OMA.S_arxiv_2608_27425

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27425.main :=
  OMA.S_arxiv_2608_27425.connected
