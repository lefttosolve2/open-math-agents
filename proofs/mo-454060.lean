import OMAStatements.S_mo_454060

namespace S

open Subgroup OMA.S_mo_454060

variable {G : Type*} [Group G]

def z33 (p : ℕ) (x : G) : Prop := ∃ k : ℕ, x ^ p ^ k = 1

theorem z33.one (p : ℕ) : z33 p (1 : G) := ⟨0, by simp⟩

theorem z33.inv {p : ℕ} {x : G} (h : z33 p x) : z33 p x⁻¹ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

theorem z33.conj {p : ℕ} {x : G} (h : z33 p x) (g : G) : z33 p (g * x * g⁻¹) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [conj_pow, hk, mul_one, mul_inv_cancel]⟩

theorem z15 (g : G) (B : ℤ) (n : ℕ) : (g ^ B) ^ n = (g ^ n) ^ B := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

theorem z33.of_mem_zpowers {p : ℕ} {x a : G} (h : z33 p x) (ha : a ∈ zpowers x) : z33 p a := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
  exact ⟨k, by rw [z15, hk, one_zpow]⟩

theorem z5 {p : ℕ} {x : G} (h : z33 p x) (hc : (orderOf x).Coprime p) :
    x = 1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf x = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k hc) h1
  exact orderOf_eq_one_iff.mp h2

theorem z8 {p n : ℕ} {x : G} (h : z33 p x) (hn : n.Coprime p) (hx : x ^ n = 1) :
    x = 1 :=
  z5 h (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hx) hn)

theorem z19 [Finite G] {p : ℕ} (hp : p.Prime) (x : G) :
    ∃ a b : G, a ∈ zpowers x ∧ b ∈ zpowers x ∧ a * b = x ∧ z33 p a ∧
      (orderOf b).Coprime p ∧ orderOf b ∣ orderOf x := by
  obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.ne_one
  have hcop : Nat.Coprime (p ^ e) m := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).pow_left e
  have hb := Int.gcd_eq_gcd_ab (p ^ e : ℕ) (m : ℕ)
  rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one] at hb
  set A := Int.gcdA (p ^ e : ℕ) (m : ℕ) with hA
  set B := Int.gcdB (p ^ e : ℕ) (m : ℕ) with hB
  have hxm : (x ^ m) ^ (p ^ e) = 1 := by
    rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one]
  have hxp : (x ^ (p ^ e)) ^ m = 1 := by
    rw [← pow_mul, ← hn, pow_orderOf_eq_one]
  have hbm : ((x ^ (p ^ e)) ^ A) ^ m = 1 := by
    rw [z15, hxp, one_zpow]
  refine ⟨(x ^ m) ^ B, (x ^ (p ^ e)) ^ A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zpow_mem (pow_mem (mem_zpowers x) _) _
  · exact zpow_mem (pow_mem (mem_zpowers x) _) _
  · rw [← zpow_natCast x m, ← zpow_natCast x (p ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add]
    have : (m : ℤ) * B + ((p ^ e : ℕ) : ℤ) * A = 1 := by
      rw [add_comm]; exact_mod_cast hb.symm
    rw [this, zpow_one]
  · exact ⟨e, by rw [z15, hxm, one_zpow]⟩
  · exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hbm)
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
  · exact (orderOf_dvd_of_pow_eq_one hbm).trans ⟨p ^ e, by rw [hn, mul_comm]⟩

theorem z10 [Finite G] (S : Subgroup G) (x : G)
    (h : ∀ p : ℕ, p.Prime → ∀ a ∈ zpowers x, z33 p a → a ∈ S) : x ∈ S := by
  induction' hn : orderOf x using Nat.strong_induction_on with n ih generalizing x
  by_cases h1 : orderOf x = 1
  · rw [orderOf_eq_one_iff.mp h1]; exact one_mem S
  · have hp : (orderOf x).minFac.Prime := Nat.minFac_prime h1
    obtain ⟨a, b, ha, hb, hab, hpa, hcb, hdb⟩ := z19 hp x
    have hbS : b ∈ S := by
      apply ih (orderOf b) _ b _ rfl
      · rw [← hn]
        refine lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos x) hdb) ?_
        intro heq
        rw [heq] at hcb
        have := Nat.Coprime.eq_one_of_dvd hcb.symm (Nat.minFac_dvd (orderOf x))
        exact hp.ne_one this
      · intro q hq c hc hqc
        exact h q hq c (zpowers_le.mpr hb hc) hqc
    rw [← hab]
    exact mul_mem (h _ hp a ha hpa) hbS

theorem z6 (N : Type*) [Group N] [Group.IsNilpotent N] :
    ∀ (a b : ℕ), a.Coprime b → ∀ x y : N, x ^ a = 1 → y ^ b = 1 → Commute x y := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun N _ _ => ∀ (a b : ℕ), a.Coprime b → ∀ x y : N, x ^ a = 1 → y ^ b = 1 → Commute x y)
    N ?_ ?_
  · intro N _ _ a b _ x y _ _; exact Subsingleton.elim _ _
  · intro N _ _ ih a b hab x y hx hy
    have hq : Commute (QuotientGroup.mk' (center N) x) (QuotientGroup.mk' (center N) y) :=
      ih a b hab _ _ (by rw [← map_pow, hx, map_one]) (by rw [← map_pow, hy, map_one])
    have hc : x⁻¹ * y⁻¹ * x * y ∈ center N := by
      have h1 : QuotientGroup.mk' (center N) (y * x) = QuotientGroup.mk' (center N) (x * y) := by
        rw [map_mul, map_mul]; exact hq.eq.symm
      have h2 := (QuotientGroup.eq (s := center N)).mp h1
      simpa [mul_assoc] using h2
    set c := x⁻¹ * y⁻¹ * x * y with hcdef
    have hcc : ∀ g : N, Commute g c := fun g => (mem_center_iff.mp hc g)
    have e1 : y⁻¹ * x * y = x * c := by rw [hcdef]; group
    have e2 : x⁻¹ * y⁻¹ * x = c * y⁻¹ := by rw [hcdef]; group
    have ca : c ^ a = 1 := by
      have : (y⁻¹ * x * y) ^ a = 1 := by
        have := conj_pow (a := y⁻¹) (b := x) (i := a)
        rw [inv_inv] at this
        rw [this, hx, mul_one, inv_mul_cancel]
      rw [e1, (hcc x).mul_pow, hx, one_mul] at this
      exact this
    have cb : c ^ b = 1 := by
      have : (x⁻¹ * y⁻¹ * x) ^ b = 1 := by
        have := conj_pow (a := x⁻¹) (b := y⁻¹) (i := b)
        rw [inv_inv] at this
        rw [this, inv_pow, hy, inv_one, mul_one, inv_mul_cancel]
      rw [e2, ((hcc y⁻¹).symm).mul_pow, inv_pow, hy, inv_one, mul_one] at this
      exact this
    have c1 : c = 1 := by
      have := pow_gcd_eq_one.mpr ⟨ca, cb⟩
      rwa [hab.gcd_eq_one, pow_one] at this
    have : x * y = y * x * c := by rw [hcdef]; group
    rw [c1, mul_one] at this
    exact this

theorem z2 {J : Subgroup G} [Group.IsNilpotent J] {p : ℕ} {x y : G}
    (hx : x ∈ J) (hy : y ∈ J) (hpx : z33 p x) (hcy : (orderOf y).Coprime p) : Commute x y := by
  obtain ⟨k, hk⟩ := hpx
  have := z6 J (p ^ k) (orderOf y) (Nat.Coprime.pow_left k hcy.symm)
    ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext (by simpa using hk)) (Subtype.ext (by simp [pow_orderOf_eq_one]))
  exact congrArg Subtype.val this.eq

theorem z33.mul_of_nilpotent {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N] {p : ℕ}
    [Fact p.Prime] {x y : N} (hx : z33 p x) (hy : z33 p y) : z33 p (x * y) := by
  let P : Sylow p N := default
  have key : ∀ z : N, z33 p z → z ∈ (P : Subgroup N) := by
    intro z hz
    have hzp : IsPGroup p (zpowers z) := by
      rintro ⟨g, hg⟩
      obtain ⟨k, hk⟩ := hz.of_mem_zpowers hg
      exact ⟨k, Subtype.ext hk⟩
    obtain ⟨Q, hQ⟩ := hzp.exists_le_sylow
    have := Sylow.unique_of_normal P inferInstance
    have hQP : Q = P := Subsingleton.elim _ _
    exact hQP ▸ hQ (mem_zpowers z)
  obtain ⟨k, hk⟩ := P.isPGroup' ⟨x * y, mul_mem (key x hx) (key y hy)⟩
  exact ⟨k, congrArg Subtype.val hk⟩

theorem z33.mul_of_mem [Finite G] {J : Subgroup G} [Group.IsNilpotent J] {p : ℕ} [Fact p.Prime]
    {x y : G} (hx : x ∈ J) (hy : y ∈ J) (hpx : z33 p x) (hpy : z33 p y) : z33 p (x * y) := by
  have h1 : z33 p (⟨x, hx⟩ : J) := by
    obtain ⟨k, hk⟩ := hpx
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have h2 : z33 p (⟨y, hy⟩ : J) := by
    obtain ⟨k, hk⟩ := hpy
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  obtain ⟨k, hk⟩ := h1.mul_of_nilpotent h2
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

def z32 (p : ℕ) (J : Subgroup G) : Subgroup G := closure {x | x ∈ J ∧ z33 p x}

theorem z29 (p : ℕ) (J : Subgroup G) : z32 p J ≤ J :=
  (closure_le J).mpr fun _ hx => hx.1

theorem z25 {p : ℕ} {J : Subgroup G} {x : G} (hx : x ∈ J) (hp : z33 p x) : x ∈ z32 p J :=
  subset_closure ⟨hx, hp⟩

theorem z11 [Finite G] {J : Subgroup G} [Group.IsNilpotent J] {p : ℕ} [Fact p.Prime]
    {x : G} (hx : x ∈ z32 p J) : z33 p x := by
  have : x ∈ J ∧ z33 p x := by
    refine closure_induction (p := fun x _ => x ∈ J ∧ z33 p x) ?_ ?_ ?_ ?_ hx
    · intro x hx; exact hx
    · exact ⟨one_mem J, z33.one p⟩
    · intro x y _ _ hx hy; exact ⟨mul_mem hx.1 hy.1, z33.mul_of_mem hx.1 hy.1 hx.2 hy.2⟩
    · intro x _ hx; exact ⟨inv_mem hx.1, hx.2.inv⟩
  exact this.2

theorem z16 [Finite G] (J : Subgroup G) [Group.IsNilpotent J] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (z32 p J) := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ := z11 hg
  exact ⟨k, Subtype.ext hk⟩

theorem z17 {p : ℕ} {N : Subgroup G} {m : G} (hm : ∀ x ∈ N, m * x * m⁻¹ ∈ N) {x : G}
    (hx : x ∈ z32 p N) : m * x * m⁻¹ ∈ z32 p N := by
  refine closure_induction (p := fun x _ => m * x * m⁻¹ ∈ z32 p N) ?_ ?_ ?_ ?_ hx
  · intro y hy; exact z25 (hm y hy.1) (hy.2.conj m)
  · simp
  · intro y z _ _ hy hz
    have : m * (y * z) * m⁻¹ = (m * y * m⁻¹) * (m * z * m⁻¹) := by group
    rw [this]; exact mul_mem hy hz
  · intro y _ hy
    have : m * y⁻¹ * m⁻¹ = (m * y * m⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hy

theorem z30 [Finite G] {p : ℕ} (hp : p.Prime) (x y : G) (hx : z33 p x)
    (hy : (orderOf y).Coprime p)
    (h1 : ∀ a ∈ zpowers (x * y * x⁻¹ * y⁻¹), (orderOf a).Coprime p → Commute x a)
    (h2 : ∀ a ∈ zpowers (x * y * x⁻¹ * y⁻¹), z33 p a → z33 p (a⁻¹ * x))
    (h3 : ∀ a ∈ zpowers (x * y * x⁻¹ * y⁻¹), z33 p a → Commute y a) : Commute x y := by
  set w := x * y * x⁻¹ * y⁻¹ with hw
  obtain ⟨a, b, ha, hb, hab, hpa, hcb, -⟩ := z19 hp w
  have hab_comm : Commute a b := by
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
    exact (Commute.refl w).zpow_zpow i j
  have hxb : Commute x b := h1 b hb hcb
  have hb1 : b = 1 := by
    obtain ⟨k₁, hk₁⟩ := h2 a ha hpa
    obtain ⟨k₂, hk₂⟩ := hx
    have e : y * x * y⁻¹ = b⁻¹ * (a⁻¹ * x) := by
      have h0 : w⁻¹ * x = y * x * y⁻¹ := by rw [hw]; group
      rw [← h0, ← hab, mul_inv_rev, mul_assoc]
    have hcomm : Commute b⁻¹ (a⁻¹ * x) :=
      (hab_comm.symm.inv_inv).mul_right hxb.symm.inv_left
    have hpow : (y * x * y⁻¹) ^ (p ^ (k₁ + k₂)) = 1 := by
      rw [conj_pow, pow_add, mul_comm, pow_mul, hk₂, one_pow, mul_one, mul_inv_cancel]
    rw [e, hcomm.mul_pow] at hpow
    have hv : (a⁻¹ * x) ^ (p ^ (k₁ + k₂)) = 1 := by rw [pow_add, pow_mul, hk₁, one_pow]
    rw [hv, mul_one, inv_pow, inv_eq_one] at hpow
    exact z5 ⟨_, hpow⟩ hcb
  have hwa : w = a := by rw [← hab, hb1, mul_one]
  have hya : Commute y a := h3 a ha hpa
  have e2 : x * y * x⁻¹ = a * y := by rw [← hwa, hw]; group
  have hpow2 : (x * y * x⁻¹) ^ (orderOf y) = 1 := by
    rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  rw [e2, hya.symm.mul_pow, pow_orderOf_eq_one, mul_one] at hpow2
  have ha1 : a = 1 := z8 hpa hy hpow2
  have hw1 : w = 1 := by rw [hwa, ha1]
  have e3 : x * y = w * (y * x) := by rw [hw]; group
  rw [hw1, one_mul] at e3
  exact e3

theorem z0 (S : Set G)
    (hS : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) : (centralizer S).Normal := by
  constructor
  intro n hn g
  rw [mem_centralizer_iff] at hn ⊢
  intro s hs
  have h1 := hn (g⁻¹ * s * g⁻¹⁻¹) (hS g⁻¹ s hs)
  have h2 : s * (g * n * g⁻¹) = g * ((g⁻¹ * s * g⁻¹⁻¹) * n) * g⁻¹ := by group
  rw [h2, h1]; group

theorem z12 {H K : Subgroup G} (h : H ≤ K) [Group.IsNilpotent K] :
    Group.IsNilpotent H :=
  Subgroup.isNilpotent_of_ker_le_center (inclusion h)
    (by rw [(MonoidHom.ker_eq_bot_iff _).mpr (inclusion_injective h)]; exact bot_le)

theorem z18 : (fitting G).Normal := sSup_normal _ (fun _ hH => hH.1)

theorem z21 (N : Subgroup G) [hN : N.Normal] (h : Group.IsNilpotent N) : N ≤ fitting G :=
  le_sSup ⟨hN, h⟩

def z34 (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅z34 H n, z34 H n⁆

theorem z26 (H : Subgroup G) (n : ℕ) : z34 H (n + 1) = z34 ⁅H, H⁆ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ⁅z34 H (n + 1), z34 H (n + 1)⁆ = ⁅z34 ⁅H, H⁆ n, z34 ⁅H, H⁆ n⁆
    rw [ih]

theorem z9 (H : Subgroup G) (n : ℕ) : z34 H n ≤ derivedSeries G n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact commutator_mono ih ih

theorem z3 (H : Subgroup G)
    (h : ∀ a ∈ ⁅H, H⁆, ∀ b ∈ H, a * b = b * a) : Group.IsNilpotent H := by
  have hker : (Abelianization.of (G := H)).ker ≤ center H := by
    intro z hz
    rw [Abelianization.ker_of] at hz
    rw [mem_center_iff]
    intro g
    have hz' : (z : G) ∈ ⁅H, H⁆ := by
      have hmap : (commutator H).map H.subtype = ⁅H, H⁆ := by
        rw [commutator_def, map_commutator, ← MonoidHom.range_eq_map, range_subtype]
      rw [← hmap]; exact mem_map_of_mem _ hz
    exact Subtype.ext (h z hz' g g.2).symm
  exact Subgroup.isNilpotent_of_ker_le_center _ hker

theorem z31 (n : ℕ) : ∀ H : Subgroup G, H.Normal → H ≤ centralizer (fitting G : Set G) →
    z34 H n = ⊥ → H ≤ fitting G := by
  induction n with
  | zero =>
    intro H _ _ h
    have : H = ⊥ := h
    rw [this]; exact bot_le
  | succ n ih =>
    intro H hH hHC hd
    have hsub : ⁅H, H⁆ ≤ H := commutator_le_right H H
    have hK : ⁅H, H⁆ ≤ fitting G :=
      ih ⁅H, H⁆ inferInstance (hsub.trans hHC) (by rwa [← z26])
    apply z21 H
    apply z3
    intro a ha b hb
    exact mem_centralizer_iff.mp (hHC hb) a (hK ha)

theorem z7 [Group.IsSolvable G] :
    centralizer (fitting G : Set G) ≤ fitting G := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp inferInstance
  have hnorm : (centralizer (fitting G : Set G)).Normal :=
    z0 _ (fun g s hs => z18.conj_mem s hs g)
  exact z31 n _ hnorm le_rfl (le_bot_iff.mp (hn ▸ z9 _ n))

theorem z4 (M K : Subgroup G)
    (h : ∀ m ∈ M, ∀ x ∈ K, m * x * m⁻¹ ∈ K) : M ≤ normalizer (K : Set G) := by
  intro m hm
  rw [mem_normalizer_iff]
  intro x
  constructor
  · exact h m hm x
  · intro hx
    have := h m⁻¹ (inv_mem hm) _ hx
    have e : m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x := by group
    rwa [e] at this

theorem z1 [Finite G] (M N : Subgroup G) [hMn : M.Normal]
    (hNM : N ≤ M) (hnorm : ∀ m ∈ M, ∀ x ∈ N, m * x * m⁻¹ ∈ N) [Group.IsNilpotent N] :
    N ≤ fitting G := by
  intro x hxN
  apply z10
  intro p hp a ha hpa
  have : Fact p.Prime := ⟨hp⟩
  have haN : a ∈ N := zpowers_le.mpr hxN ha
  have hA : IsPGroup p (z32 p N) := z16 N p
  let PM : Sylow p M := default
  set T : Subgroup G := (PM : Subgroup M).map M.subtype with hT
  have hTp : IsPGroup p T := PM.isPGroup'.map _
  have hTM : T ≤ M := map_subtype_le _
  have hTmax : ∀ Q : Subgroup G, IsPGroup p Q → Q ≤ M → T ≤ Q → Q = T := by
    intro Q hQ hQM hTQ
    have h1 : Q.subgroupOf M = PM :=
      PM.is_maximal' (hQ.comap_of_injective M.subtype M.subtype_injective) (by
        intro z hz
        rw [mem_subgroupOf]
        exact hTQ (mem_map_of_mem _ hz))
    rw [hT, ← h1]
    ext z
    constructor
    · intro hz
      exact ⟨⟨z, hQM hz⟩, mem_subgroupOf.mpr hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact mem_subgroupOf.mp hy
  have hconj : ∀ g : G, ∀ x ∈ z32 p N, g * x * g⁻¹ ∈ T := by
    intro g x hx
    set K : Subgroup G := (z32 p N).map (MulAut.conj g).toMonoidHom with hK
    have hKp : IsPGroup p K := hA.map _
    have hKM : K ≤ M := by
      rintro _ ⟨y, hy, rfl⟩
      exact hMn.conj_mem y (hNM (z29 p N hy)) g
    have hKnorm : M ≤ normalizer (K : Set G) := by
      apply z4
      rintro m hm _ ⟨y, hy, rfl⟩
      have hm' : g⁻¹ * m * g⁻¹⁻¹ ∈ M := hMn.conj_mem m hm g⁻¹
      refine ⟨(g⁻¹ * m * g⁻¹⁻¹) * y * (g⁻¹ * m * g⁻¹⁻¹)⁻¹,
        z17 (hnorm _ hm') hy, ?_⟩
      show g * ((g⁻¹ * m * g⁻¹⁻¹) * y * (g⁻¹ * m * g⁻¹⁻¹)⁻¹) * g⁻¹ = m * (g * y * g⁻¹) * m⁻¹
      group
    have hsup : IsPGroup p (T ⊔ K : Subgroup G) :=
      IsPGroup.to_sup_of_normal_right' hTp hKp (hTM.trans hKnorm)
    have hEq := hTmax (T ⊔ K) hsup (sup_le hTM hKM) le_sup_left
    have hKT : K ≤ T := hEq ▸ (le_sup_right : K ≤ T ⊔ K)
    exact hKT ⟨x, hx, rfl⟩
  have hB : normalClosure (z32 p N : Set G) ≤ T := by
    rw [normalClosure, closure_le]
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨g, hg⟩ := isConj_iff.mp hxy
    rw [← hg]; exact hconj g x hx
  have hBp : IsPGroup p (normalClosure (z32 p N : Set G)) := hTp.to_le hB
  have hBn : Group.IsNilpotent (normalClosure (z32 p N : Set G)) := hBp.isNilpotent
  exact z21 _ hBn (subset_normalClosure (z25 haN hpa))

def z36 (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  centralizer {g : G | g ∈ fitting G ∧ (orderOf g).Coprime p}

def z35 (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  centralizer {g : G | g ∈ fitting G ∧ z33 p g}

theorem z27 (p : ℕ) : (z36 G p).Normal := by
  apply z0
  rintro g s ⟨hs, hc⟩
  refine ⟨z18.conj_mem s hs g, ?_⟩
  have : orderOf (g * s * g⁻¹) = orderOf s := (MulAut.conj g).orderOf_eq s
  rwa [this]

theorem z22 (p : ℕ) : (z35 G p).Normal := by
  apply z0
  rintro g s ⟨hs, hc⟩
  exact ⟨z18.conj_mem s hs g, hc.conj g⟩

theorem z23 {J : Subgroup G} [Group.IsNilpotent J] (hFJ : fitting G ≤ J) {p : ℕ} {x : G}
    (hx : x ∈ J) (hpx : z33 p x) : x ∈ z36 G p := by
  rw [z36, mem_centralizer_iff]
  intro g hg
  exact (z2 hx (hFJ hg.1) hpx hg.2).eq.symm

theorem z13 {J : Subgroup G} [Group.IsNilpotent J] (hFJ : fitting G ≤ J) {p : ℕ}
    {y : G} (hy : y ∈ J) (hcy : (orderOf y).Coprime p) : y ∈ z35 G p := by
  rw [z35, mem_centralizer_iff]
  intro g hg
  exact (z2 (hFJ hg.1) hy hg.2 hcy).eq

theorem z28 [Finite G] {p : ℕ} (hp : p.Prime) :
    z36 G p ⊓ z35 G p ≤ centralizer (fitting G : Set G) := by
  intro z hz
  rw [mem_centralizer_iff]
  intro g hg
  obtain ⟨a, b, ha, hb, hab, hpa, hcb, -⟩ := z19 hp g
  have haF : a ∈ fitting G := zpowers_le.mpr hg ha
  have hbF : b ∈ fitting G := zpowers_le.mpr hg hb
  have h1 : a * z = z * a := mem_centralizer_iff.mp hz.2 a ⟨haF, hpa⟩
  have h2 : b * z = z * b := mem_centralizer_iff.mp hz.1 b ⟨hbF, hcb⟩
  rw [← hab, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

theorem z14 [Finite G] [Group.IsSolvable G] {J : Subgroup G} (hJ : IsFischer J)
    {p : ℕ} [hpf : Fact p.Prime] (Q : Subgroup G) (hQ : IsPGroup p Q) (hQC : Q ≤ z36 G p)
    (hJQ : ∀ x ∈ J, z33 p x → x ∈ Q) : Q ≤ J := by
  obtain ⟨hJn, hFJ, hJmax⟩ := hJ
  have hp : p.Prime := hpf.out
  set R := closure {y | y ∈ J ∧ (orderOf y).Coprime p} with hR
  have hRJ : R ≤ J := (closure_le J).mpr fun _ h => h.1
  have hcomm : ∀ x ∈ Q, ∀ y ∈ J, (orderOf y).Coprime p → Commute x y := by
    intro x hx y hy hcy
    have hpx : z33 p x := by
      obtain ⟨k, hk⟩ := hQ ⟨x, hx⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    have hxC := hQC hx
    have hyC : y ∈ z35 G p := z13 hFJ hy hcy
    have hwC : x * y * x⁻¹ * y⁻¹ ∈ z36 G p ⊓ z35 G p := by
      refine mem_inf.mpr ⟨?_, ?_⟩
      · have e : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
        rw [e]; exact mul_mem hxC ((z27 p).conj_mem _ (inv_mem hxC) y)
      · have e : x * y * x⁻¹ * y⁻¹ = (x * y * x⁻¹) * y⁻¹ := by group
        rw [e]; exact mul_mem ((z22 p).conj_mem _ hyC x) (inv_mem hyC)
    have hwF : x * y * x⁻¹ * y⁻¹ ∈ fitting G := z7 (z28 hp hwC)
    apply z30 hp x y hpx hcy
    · intro a ha hca
      exact (mem_centralizer_iff.mp hxC a ⟨zpowers_le.mpr hwF ha, hca⟩).symm
    · intro a ha hpa
      have haQ : a ∈ Q := hJQ a (hFJ (zpowers_le.mpr hwF ha)) hpa
      obtain ⟨k, hk⟩ := hQ ⟨a⁻¹ * x, mul_mem (inv_mem haQ) hx⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    · intro a ha hpa
      exact (mem_centralizer_iff.mp hyC a ⟨zpowers_le.mpr hwF ha, hpa⟩).symm
  have hcommR : ∀ (x : Q) (y : R), Commute (Q.subtype x) (R.subtype y) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hle : R ≤ centralizer {x} := (closure_le _).mpr (fun y hy =>
      mem_centralizer_iff.mpr (fun h hh => by
        rw [Set.mem_singleton_iff.mp hh]; exact (hcomm x hx y hy.1 hy.2).eq))
    exact mem_centralizer_iff.mp (hle hy) x rfl
  have hK : Group.IsNilpotent (Q ⊔ R : Subgroup G) := by
    have : Group.IsNilpotent Q := hQ.isNilpotent
    have : Group.IsNilpotent R := z12 hRJ
    have hrange : (MonoidHom.noncommCoprod Q.subtype R.subtype hcommR).range = Q ⊔ R := by
      rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
    rw [← hrange]
    exact Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  have hJK : J ≤ Q ⊔ R := by
    intro x hx
    obtain ⟨a, b, ha, hb, hab, hpa, hcb, -⟩ := z19 hp x
    rw [← hab]
    exact mul_mem (mem_sup_left (hJQ a (zpowers_le.mpr hx ha) hpa))
      (mem_sup_right (subset_closure ⟨zpowers_le.mpr hx hb, hcb⟩))
  have hEq := hJmax (Q ⊔ R) hK hJK
  exact hEq ▸ (le_sup_left : Q ≤ Q ⊔ R)

theorem z20 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] (J M : Subgroup G)
    [hMn : M.Normal] (hJ : IsFischer J) : IsFischer ((J ⊓ M).subgroupOf M) := by
  have hJ' := hJ
  obtain ⟨hJn, hFJ, hJmax⟩ := hJ
  have hFn : Group.IsNilpotent (fitting G) := z12 hFJ
  refine ⟨?_, ?_, ?_⟩
  · have : Group.IsNilpotent (J ⊓ M : Subgroup G) := z12 inf_le_left
    exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe inf_le_right).symm
  · apply sSup_le
    rintro N' ⟨hN'n, hN'nil⟩
    have hN : N'.map M.subtype ≤ fitting G := by
      have : Group.IsNilpotent (N'.map M.subtype) :=
        Group.nilpotent_of_mulEquiv (N'.equivMapOfInjective M.subtype M.subtype_injective)
      apply z1 M _ (map_subtype_le N')
      rintro m hm _ ⟨y, hy, rfl⟩
      exact ⟨⟨m, hm⟩ * y * ⟨m, hm⟩⁻¹, hN'n.conj_mem y hy ⟨m, hm⟩, by simp⟩
    intro y hy
    rw [mem_subgroupOf]
    exact ⟨hFJ (hN (mem_map_of_mem _ hy)), y.2⟩
  · intro L' hL'n hJL'
    set L := L'.map M.subtype with hL
    have hLn : Group.IsNilpotent L :=
      Group.nilpotent_of_mulEquiv (L'.equivMapOfInjective M.subtype M.subtype_injective)
    have hLM : L ≤ M := map_subtype_le L'
    have hJML : J ⊓ M ≤ L := by
      intro x hx
      exact ⟨⟨x, hx.2⟩, hJL' (mem_subgroupOf.mpr hx), rfl⟩
    have key : L ≤ J := by
      intro x hx
      apply z10
      intro p hp a ha hpa
      have hpf : Fact p.Prime := ⟨hp⟩
      have haL : a ∈ L := zpowers_le.mpr hx ha
      have hLpC : z32 p L ≤ z36 G p := by
        refine (closure_le _).mpr ?_
        rintro x ⟨hxL, hpx⟩
        rw [z36, SetLike.mem_coe, mem_centralizer_iff]
        rintro g ⟨hgF, hcg⟩
        have hwF : x * g * x⁻¹ * g⁻¹ ∈ fitting G := by
          have e : x * g * x⁻¹ * g⁻¹ = (x * g * x⁻¹) * g⁻¹ := by group
          rw [e]; exact mul_mem (z18.conj_mem g hgF x) (inv_mem hgF)
        have hwM : x * g * x⁻¹ * g⁻¹ ∈ M := by
          have e : x * g * x⁻¹ * g⁻¹ = x * (g * x⁻¹ * g⁻¹) := by group
          rw [e]; exact mul_mem (hLM hxL) (hMn.conj_mem _ (inv_mem (hLM hxL)) g)
        have hwL : x * g * x⁻¹ * g⁻¹ ∈ L := hJML ⟨hFJ hwF, hwM⟩
        have hcomm : Commute x g := by
          apply z30 hp x g hpx hcg
          · intro a ha hca
            exact z2 hxL (zpowers_le.mpr hwL ha) hpx hca
          · intro a ha hpa
            exact z33.mul_of_mem (inv_mem (zpowers_le.mpr hwL ha)) hxL hpa.inv hpx
          · intro a ha hpa
            exact (z2 (zpowers_le.mpr hwF ha) hgF hpa hcg).symm
        exact hcomm.eq.symm
      have hJpC : z32 p J ≤ z36 G p :=
        (closure_le _).mpr (fun x hx => z23 hFJ hx.1 hx.2)
      have hJpmax : ∀ Q : Subgroup G, IsPGroup p Q → Q ≤ z36 G p → z32 p J ≤ Q →
          Q = z32 p J := by
        intro Q hQ hQC hJQ
        apply le_antisymm _ hJQ
        intro x hx
        have hxJ : x ∈ J :=
          z14 hJ' Q hQ hQC (fun x hx hpx => hJQ (z25 hx hpx)) hx
        obtain ⟨k, hk⟩ := hQ ⟨x, hx⟩
        exact z25 hxJ ⟨k, congrArg Subtype.val hk⟩
      let P : Sylow p (z36 G p) :=
        { toSubgroup := (z32 p J).subgroupOf (z36 G p)
          isPGroup' := (z16 J p).comap_of_injective (z36 G p).subtype
            (z36 G p).subtype_injective
          is_maximal' := by
            intro Q' hQ' hle
            have h1 := hJpmax (Q'.map (z36 G p).subtype) (hQ'.map _) (map_subtype_le _) (by
              intro z hz
              exact ⟨⟨z, hJpC hz⟩, hle (mem_subgroupOf.mpr hz), rfl⟩)
            rw [← h1]
            exact (comap_map_eq_self_of_injective (z36 G p).subtype_injective Q').symm }
      obtain ⟨Q', hQ'⟩ := ((z16 L p).comap_of_injective (z36 G p).subtype
        (z36 G p).subtype_injective).exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (z36 G p) P Q'
      have hmove : ∀ x ∈ z32 p L, (g : G)⁻¹ * x * (g : G) ∈ z32 p J := by
        intro x hx
        have h1 : (⟨x, hLpC hx⟩ : z36 G p) ∈ ((g • P : Sylow p (z36 G p)) : Subgroup (z36 G p)) := by
          rw [hg]; exact hQ' (mem_subgroupOf.mpr hx)
        rw [Sylow.coe_subgroup_smul, mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
          MulAut.conj_inv_apply] at h1
        exact mem_subgroupOf.mp h1
      have hmap : (z32 p L).map (MulAut.conj (g : G)⁻¹).toMonoidHom ≤ z32 p J ⊓ M := by
        rintro _ ⟨x, hx, rfl⟩
        refine mem_inf.mpr ⟨?_, ?_⟩
        · have := hmove x hx
          simpa [MulAut.conj_apply] using this
        · have := hMn.conj_mem x (hLM (z29 p L hx)) (g : G)⁻¹
          simpa [MulAut.conj_apply] using this
      have hle2 : z32 p J ⊓ M ≤ z32 p L := by
        intro x hx
        exact z25 (hJML ⟨z29 p J hx.1, hx.2⟩) (z11 hx.1)
      have hcard : Nat.card (z32 p L) ≤ Nat.card (z32 p J ⊓ M : Subgroup G) := by
        rw [← card_map_of_injective (K := z32 p L)
          (f := (MulAut.conj (g : G)⁻¹).toMonoidHom) (MulAut.conj (g : G)⁻¹).injective]
        exact card_le_of_le hmap
      have heq : z32 p J ⊓ M = z32 p L := eq_of_le_of_card_ge hle2 hcard
      have haJM : a ∈ z32 p J ⊓ M := heq ▸ z25 haL hpa
      exact z29 p J haJM.1
    apply le_antisymm
    · intro y hy
      rw [mem_subgroupOf]
      exact ⟨key (mem_map_of_mem _ hy), y.2⟩
    · exact hJL'

theorem IsFischer.map_equiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {J : Subgroup G₁} (hJ : IsFischer J) : IsFischer (J.map e.toMonoidHom) := by
  obtain ⟨hJn, hFJ, hJmax⟩ := hJ
  have hcomapnil : ∀ K : Subgroup G₂, Group.IsNilpotent K →
      Group.IsNilpotent (K.comap e.toMonoidHom) := by
    intro K hK
    have h : K.comap e.toMonoidHom = K.map e.symm.toMonoidHom := comap_equiv_eq_map_symm e K
    rw [h]
    exact Group.nilpotent_of_mulEquiv (e.symm.subgroupMap K)
  refine ⟨Group.nilpotent_of_mulEquiv (e.subgroupMap J), ?_, ?_⟩
  · apply sSup_le
    rintro N ⟨hNn, hNnil⟩
    have h1 : N.comap e.toMonoidHom ≤ fitting G₁ :=
      le_sSup ⟨hNn.comap _, hcomapnil N hNnil⟩
    intro y hy
    refine ⟨e.symm y, hFJ (h1 ?_), by simp⟩
    rw [mem_comap]
    simpa using hy
  · intro K hK hJK
    have h1 : K.comap e.toMonoidHom = J := by
      apply hJmax _ (hcomapnil K hK)
      intro x hx
      exact hJK (mem_map_of_mem _ hx)
    rw [← h1]
    exact (map_comap_eq_self_of_surjective e.surjective K).symm

theorem z24 (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] (J M : Subgroup G)
    (hJ : IsFischer J) (hM : M.IsSubnormal) : IsFischer ((J ⊓ M).subgroupOf M) := by
  induction hM with
  | top =>
    have h1 := IsFischer.map_equiv (topEquiv (G := G)).symm hJ
    have h2 : J.map (topEquiv (G := G)).symm.toMonoidHom = (J ⊓ ⊤).subgroupOf ⊤ := by
      ext ⟨x, hx⟩
      rw [mem_map_equiv, mem_subgroupOf]
      simp
    rw [← h2]; exact h1
  | step H K hHK hK hN ih =>
    have h1 := z20 ((J ⊓ K).subgroupOf K) (H.subgroupOf K) ih
    have h2 := IsFischer.map_equiv (subgroupOfEquivOfLe hHK) h1
    have h3 : (((J ⊓ K).subgroupOf K ⊓ H.subgroupOf K).subgroupOf (H.subgroupOf K)).map
        (subgroupOfEquivOfLe hHK).toMonoidHom = (J ⊓ H).subgroupOf H := by
      ext ⟨x, hx⟩
      rw [mem_map_equiv, mem_subgroupOf, mem_subgroupOf]
      simp [mem_subgroupOf, subgroupOfEquivOfLe, hx]
    rw [← h3]; exact h2

end S

theorem OMA.solution : type_of% @OMA.S_mo_454060.main := by
  intro G _ _ _ J M hJ hM
  exact S.z24 G J M hJ hM
