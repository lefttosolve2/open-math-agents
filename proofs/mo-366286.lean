import OMAStatements.S_mo_366286

noncomputable section
open Polynomial
namespace OMA.S_mo_366286

private lemma comp_iff (c : ℂˣ) (qs : List Row) : rowHolds c (compressRows qs) ↔ ∀ q ∈ qs, c ^ q.1 = q.2 := by
  have cb (q r : Row) : rowHolds c (combineRows q r) ↔ c ^ q.1 = q.2 ∧ c ^ r.1 = r.2 := by
    let d : ℤ := Int.gcd q.1 r.1
    let w := q.2 ^ Int.gcdA q.1 r.1 * r.2 ^ Int.gcdB q.1 r.1
    have hL : d * (q.1 / d) = q.1 := by rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
    have hR : d * (r.1 / d) = r.1 := by rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
    have fw (hq : c ^ q.1 = q.2) (hr : c ^ r.1 = r.2) : c ^ d = w := by
      dsimp [w, d]; rw [Int.gcd_eq_gcd_ab q.1 r.1, zpow_add, zpow_mul, zpow_mul, hq, hr]
    unfold combineRows; change rowHolds c (if w ^ (q.1 / d) = q.2 ∧ w ^ (r.1 / d) = r.2 then some (d, w) else none) ↔ _
    split_ifs with ok
    · exact ⟨fun h => ⟨by rw [← ok.1, ← (show c ^ d = w from h), ← zpow_mul, hL], by rw [← ok.2, ← (show c ^ d = w from h), ← zpow_mul, hR]⟩,
        fun ⟨hq, hr⟩ => fw hq hr⟩
    · exact ⟨False.elim, fun ⟨hq, hr⟩ => ok ⟨by rwa [← fw hq hr, ← zpow_mul, hL], by rwa [← fw hq hr, ← zpow_mul, hR]⟩⟩
  induction qs with
  | nil => simp [compressRows, rowHolds]
  | cons q qs ih =>
    simp only [compressRows, List.forall_mem_cons]
    cases h : compressRows qs with
    | none => simp only [h, rowHolds] at ih; exact ⟨False.elim, fun hh => ih.mpr hh.2⟩
    | some r => simp only [h, rowHolds] at ih; simp only [Option.bind_some, cb, ih]

private lemma comp_root {qs : List Row} {s : Row} (h : compressRows qs = some s) :
    s.1 = (exponentGCD qs : ℤ) ∧ ∃ c : ℂˣ, c ^ s.1 = s.2 := by
  have hE : ∀ {qs : List Row} {s : Row}, compressRows qs = some s → s.1 = (exponentGCD qs : ℤ) := by
    intro qs; induction qs with
    | nil => intro s hs; simp [← Option.some.inj hs, exponentGCD]
    | cons q qs ih =>
      intro s hs; cases hg : compressRows qs with
      | none => simp [compressRows, hg] at hs
      | some r =>
        simp only [compressRows, hg, Option.bind_some, combineRows] at hs
        split_ifs at hs; injection hs with hh; simp [← hh, exponentGCD, ih hg]
  have hN : 0 ≤ s.1 ∧ (s.1 = 0 → s.2 = 1) := by
    cases qs with
    | nil => simp [← Option.some.inj h]
    | cons q qs =>
      simp only [compressRows] at h
      cases hg : compressRows qs with
      | none => simp [hg] at h
      | some r =>
        simp only [hg, Option.bind_some, combineRows] at h
        split_ifs at h with ok; injection h with h; subst s
        refine ⟨by positivity, fun hd => ?_⟩
        dsimp only at hd
        obtain ⟨hq, hr⟩ := Int.gcd_eq_zero_iff.mp (by exact_mod_cast hd : Int.gcd q.1 r.1 = 0)
        simp only [hq, hr, Int.zero_ediv, zpow_zero] at ok; simp [← ok.1, ← ok.2]
  refine ⟨hE h, ?_⟩
  by_cases hz : s.1 = 0
  · exact ⟨1, by simp [hN.2 hz, hz]⟩
  · have hh : 0 < s.1.toNat := by omega
    obtain ⟨z, hz'⟩ := IsAlgClosed.exists_pow_nat_eq (s.2 : ℂ) hh
    have hn : z ≠ 0 := fun he => s.2.ne_zero (by rw [he, zero_pow hh.ne'] at hz'; exact hz'.symm)
    exact ⟨Units.mk0 z hn, by rw [show s.1 = (s.1.toNat : ℤ) by omega, zpow_natCast]; exact Units.ext hz'⟩

private def tm (f g : RatFunc ℂ) (x : ℂ) : ℂˣ :=
  (-1 : ℂˣ) ^ (ord f x * ord g x) * (unitOf f x ^ ord g x / unitOf g x ^ ord f x)
private def gp (f g : RatFunc ℂ) : Prop := ∀ x : ℂ, tm f g x = 1 ∨ tm f g x = -1

private lemma res_ne {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) : residual p x ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero x hp
private lemma uVal {f : RatFunc ℂ} (hf : f ≠ 0) (x : ℂ) : (unitOf f x : ℂ) = residual f.num x / residual f.denom x := by
  simp [unitOf, asUnit, res_ne (RatFunc.num_ne_zero hf) x, res_ne f.denom_ne_zero x]

private lemma sc_num (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).denom = f.denom ∧ (scale b f).num = C (b : ℂ) * f.num := by
  have sr (b : ℂˣ) (f : RatFunc ℂ) : scale b f = algebraMap ℂ[X] (RatFunc ℂ) (C (b : ℂ) * f.num) / algebraMap ℂ[X] (RatFunc ℂ) f.denom := by
    rw [map_mul, RatFunc.algebraMap_C, mul_div_assoc, RatFunc.num_div_denom]; rfl
  have sd (b : ℂˣ) (f : RatFunc ℂ) : (scale b f).denom ∣ f.denom := (RatFunc.denom_dvd f.denom_ne_zero).mpr ⟨_, sr b f⟩
  have hd : (scale b f).denom = f.denom :=
    eq_of_dvd_of_natDegree_le_of_leadingCoeff (sd b f)
      (natDegree_le_of_dvd (by simpa [scale] using sd b⁻¹ (scale b f)) (scale b f).denom_ne_zero)
      (by rw [(RatFunc.monic_denom _).leadingCoeff, (RatFunc.monic_denom _).leadingCoeff])
  have eq := (RatFunc.num_mul_eq_mul_denom_iff (x := scale b f) f.denom_ne_zero).mpr (sr b f)
  rw [hd] at eq; exact ⟨hd, mul_right_cancel₀ f.denom_ne_zero eq⟩

private lemma sc_ne (b : ℂˣ) {f : RatFunc ℂ} (hf : f ≠ 0) : scale b f ≠ 0 :=
  mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr b.ne_zero) hf

private lemma ld_sc (b : ℂˣ) {f : RatFunc ℂ} (hf : f ≠ 0) : leading (scale b f) = b * leading f := by
  have lv {h : RatFunc ℂ} (hh : h ≠ 0) : (leading h : ℂ) = h.num.leadingCoeff / h.denom.leadingCoeff := by
    simp [leading, asUnit, leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hh), leadingCoeff_ne_zero.mpr h.denom_ne_zero]
  exact Units.ext <| by
    rw [lv (sc_ne b hf), Units.val_mul, lv hf, (sc_num b f).1, (sc_num b f).2, leadingCoeff_mul, leadingCoeff_C]; ring

private lemma orig_iff (f g : RatFunc ℂ) : gp f g ↔ rowHolds (leading g) (solve f g) := by
  classical
  have tsi (x : ℂ) : tm f g x = 1 ∨ tm f g x = -1 ↔
      leading g ^ (2 * ord f x) = (unitOf f x ^ ord g x / normalizedUnit g x ^ ord f x) ^ 2 := by
    have s2 : tm f g x = 1 ∨ tm f g x = -1 ↔ tm f g x ^ 2 = 1 :=
      ⟨fun h => by rcases h with h | h <;> simp [h], fun h => by
        have ha := congrArg (fun b : ℂˣ => (b : ℂ)) h
        simp only [Units.val_pow_eq_pow_val, Units.val_one] at ha
        exact (eq_or_eq_neg_of_sq_eq_sq _ _ (show (tm f g x : ℂ) ^ 2 = (1 : ℂ) ^ 2 by simpa using ha)).imp Units.ext Units.ext⟩
    rw [s2]; let m := ord f x; let n := ord g x; let A := unitOf f x; let B := normalizedUnit g x; let c := leading g
    have hg : unitOf g x = c * B := by dsimp [c, B, normalizedUnit]; simp [div_eq_mul_inv]
    have hsg : ((-1 : ℂˣ) ^ (m * n)) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm (m * n), zpow_mul]; norm_num
    have hi : tm f g x ^ 2 = (A ^ n / B ^ m) ^ 2 / c ^ (2 * m) := by
      change (((-1 : ℂˣ) ^ (m * n)) * (A ^ n / (unitOf g x) ^ m)) ^ 2 = _
      rw [mul_pow, hsg, one_mul, hg, mul_zpow, zpow_mul]
      simp [mul_pow, div_eq_mul_inv, mul_comm, mul_left_comm]
      rw [← zpow_natCast, ← zpow_natCast c, ← zpow_mul, ← zpow_mul]; ac_rfl
    rw [hi, div_eq_one]; exact eq_comm
  rw [solve, comp_iff]; constructor
  · intro hg q hm; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm; exact (tsi x).mp (hg x)
  · intro hs x; by_cases hx : x ∈ support f ∪ support g
    · exact (tsi x).mpr (hs _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩))
    · rw [Finset.mem_union, not_or] at hx
      have oo {h : RatFunc ℂ} (hh : x ∉ support h) : ord h x = 0 := by
        simp only [support, Finset.mem_union, Multiset.mem_toFinset, not_or] at hh
        have nr (p : ℂ[X]) (hp : x ∉ p.roots) : p.rootMultiplicity x = 0 :=
          if h0 : p = 0 then by simp [h0] else rootMultiplicity_eq_zero fun hr => hp ((mem_roots h0).mpr hr)
        simp [ord, nr h.num hh.1, nr h.denom hh.2]
      exact Or.inl (by simp [tm, oo hx.1, oo hx.2])

private lemma wl_iff (f g : RatFunc ℂ) (hg : g ≠ 0) (c : ℂˣ) : gp f (withLeading g c) ↔ rowHolds c (solve f g) := by
  classical
  have mC (b : ℂˣ) (p : ℂ[X]) (x : ℂ) : (C (b : ℂ) * p).rootMultiplicity x = p.rootMultiplicity x := by
    rw [← count_roots, roots_C_mul _ b.ne_zero, count_roots]
  have rC (b : ℂˣ) (p : ℂ[X]) (x : ℂ) : residual (C (b : ℂ) * p) x = (b : ℂ) * residual p x := by
    let h : ℂ[X] := (X - C x) ^ p.rootMultiplicity x
    have hf : h * (p /ₘ h) = p := p.pow_mul_divByMonic_rootMultiplicity_eq x
    unfold residual; rw [mC]
    change ((C (b : ℂ) * p) /ₘ h).eval x = (b : ℂ) * (p /ₘ h).eval x
    rw [show C (b : ℂ) * p = h * (C (b : ℂ) * (p /ₘ h)) from (congrArg (C (b : ℂ) * ·) hf.symm).trans (by ring),
      mul_divByMonic_cancel_left _ ((monic_X_sub_C _).pow _), eval_mul, eval_C]
  rw [orig_iff]
  have sm : solve f (withLeading g c) = solve f g := by
    unfold solve symbolRows withLeading
    rw [show support (scale (c / leading g) g) = support g by simp [support, (sc_num _ g).1, (sc_num _ g).2, roots_C_mul _ (c / leading g).ne_zero]]
    rw [show symbolRow f (scale (c / leading g) g) = symbolRow f g from funext fun x => by
      have os : ord (scale (c / leading g) g) x = ord g x := by rw [ord, ord, (sc_num _ g).1, (sc_num _ g).2, mC]
      have us : unitOf (scale (c / leading g) g) x = (c / leading g) * unitOf g x := Units.ext <| by
        rw [uVal (sc_ne _ hg), Units.val_mul, uVal hg, (sc_num _ g).1, (sc_num _ g).2, rC]; ring
      simp only [symbolRow, os, normalizedUnit, us, ld_sc _ hg]
      rw [show (c / leading g * unitOf g x) / (c / leading g * leading g) = unitOf g x / leading g by ext; push_cast; field_simp]]
  rw [sm, withLeading, ld_sc _ hg]; simp

private lemma sp_iff (f g : RatFunc ℂ) (hf : f ≠ 0) (hg : g ≠ 0) : sourcePair f g ↔ gp f g := by
  let emb (p : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p
  let RAt (x : ℂ) (h : RatFunc ℂ) (u : ℂ) : Prop :=
    ∃ p q : ℂ[X], p.eval x ≠ 0 ∧ q.eval x ≠ 0 ∧ h = emb p / emb q ∧ u = p.eval x / q.eval x
  have rEv {x u : ℂ} {h : RatFunc ℂ} (hr : RAt x h u) : RatFunc.eval (RingHom.id ℂ) x h = u := by
    obtain ⟨p, q, _, hq, hh, rfl⟩ := hr
    have hq' : q ≠ 0 := fun he => hq (by simp [he])
    obtain ⟨r, hr'⟩ := (RatFunc.denom_dvd hq').mpr ⟨p, hh⟩
    have hd' : h.denom.eval x ≠ 0 := fun he => hq (by rw [hr', eval_mul, he, zero_mul])
    have heq := congrArg (fun s : ℂ[X] => s.eval x) ((RatFunc.num_mul_eq_mul_denom_iff hq').mpr hh)
    simp only [eval_mul] at heq; simpa [RatFunc.eval] using (div_eq_div_iff hd' hq).mpr heq
  have rMul {x u v : ℂ} {h k : RatFunc ℂ} (hh : RAt x h u) (hk : RAt x k v) : RAt x (h * k) (u * v) := by
    obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hh; obtain ⟨r, s, hr, hs, rfl, rfl⟩ := hk
    exact ⟨p * r, q * s, by simpa only [eval_mul] using mul_ne_zero hp hr,
      by simpa only [eval_mul] using mul_ne_zero hq hs, by simp [emb, div_mul_div_comm], by simp [div_mul_div_comm]⟩
  have rInv {x u : ℂ} {h : RatFunc ℂ} (hh : RAt x h u) : RAt x h⁻¹ u⁻¹ := by
    obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hh; exact ⟨q, p, hq, hp, by simp, by simp⟩
  have rZp {x u : ℂ} {h : RatFunc ℂ} (hh : RAt x h u) (n : ℤ) : RAt x (h ^ n) (u ^ n) := by
    have rP : ∀ k : ℕ, RAt x (h ^ k) (u ^ k) := fun k => by
      induction k with
      | zero => exact ⟨1, 1, by simp, by simp, by simp [emb], by simp⟩
      | succ k ih => simpa [pow_succ] using rMul ih hh
    cases n with | ofNat k => simpa using rP k | negSucc k => simpa using rInv (rP (k + 1))
  unfold sourcePair gp; refine forall_congr' fun x => ?_
  let m := ord f x; let n := ord g x; let t := emb (X - C x)
  let rP (p : ℂ[X]) := p /ₘ (X - C x) ^ p.rootMultiplicity x
  let F := emb (rP f.num) / emb (rP f.denom); let G := emb (rP g.num) / emb (rP g.denom)
  have fac (h : RatFunc ℂ) : h = t ^ ord h x * (emb (rP h.num) / emb (rP h.denom)) := by
    have ep (p : ℂ[X]) : emb p = t ^ p.rootMultiplicity x * emb (rP p) := by
      dsimp [t, rP]; rw [← map_pow, ← map_mul, p.pow_mul_divByMonic_rootMultiplicity_eq x]
    calc h = emb h.num / emb h.denom := (RatFunc.num_div_denom h).symm
      _ = _ := by rw [ep h.num, ep h.denom]; dsimp only [ord, t, emb]; rw [zpow_sub₀ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero x)), zpow_natCast, zpow_natCast]; ring
  have hx : f ^ n / g ^ m = F ^ n / G ^ m := by
    calc _ = (t ^ m * F) ^ n / (t ^ n * G) ^ m := congrArg₂ (fun a b : RatFunc ℂ => a ^ n / b ^ m) (fac f) (fac g)
      _ = _ := by rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm n m, mul_div_mul_left _ _ (zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero x)))]
  have rF : RAt x F (unitOf f x : ℂ) := ⟨_, _, res_ne (RatFunc.num_ne_zero hf) x, res_ne f.denom_ne_zero x, rfl, uVal hf x⟩
  have rG : RAt x G (unitOf g x : ℂ) := ⟨_, _, res_ne (RatFunc.num_ne_zero hg) x, res_ne g.denom_ne_zero x, rfl, uVal hg x⟩
  have he := rEv (rMul (rZp rF n) (rInv (rZp rG m)))
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at he
  have ht : (tm f g x : ℂ) = (-1 : ℂ) ^ (m * n) * RatFunc.eval (RingHom.id ℂ) x (f ^ n / g ^ m) := by
    rw [hx, he]; simp [tm, m, n]
  dsimp only; rw [← ht]
  exact ⟨fun h => h.imp Units.ext Units.ext, fun h => by rcases h with h | h <;> simp [h]⟩

end OMA.S_mo_366286

theorem OMA.solution : type_of% @OMA.S_mo_366286.main := by
  open OMA.S_mo_366286 in
  intro f g hf hg
  have hs (c : ℂˣ) : sourcePair f (withLeading g c) ↔ gp f (withLeading g c) := sp_iff _ _ hf (sc_ne _ hg)
  simp_rw [sp_iff f g hf hg, hs]
  refine ⟨orig_iff _ _, wl_iff f g hg, fun n w hw => ?_⟩
  obtain ⟨hE, v, hv⟩ := comp_root hw
  have hc (c : ℂˣ) : gp f (withLeading g c) ↔ c ^ n = w := by rw [wl_iff f g hg, hw]; rfl
  refine ⟨hE, ⟨v, fun c => (hc c).trans (by rw [div_zpow, hv, div_eq_one])⟩, fun hn => ?_⟩
  have eqn (z : ℂˣ) : z ^ n = z ^ n.toNat := by conv_lhs => rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
  have hne : NeZero n.toNat := ⟨by omega⟩
  let e1 := Equiv.subtypeEquivRight fun c => (hc c).trans (by rw [eqn])
  let e2 : {z : ℂˣ // z ^ n.toNat = w} ≃ rootsOfUnity n.toNat ℂ :=
    { toFun := fun z => ⟨z.val / v, (mem_rootsOfUnity n.toNat _).mpr (by rw [div_pow, z.property, ← eqn, hv, div_self'])⟩
      invFun := fun z => ⟨z.val * v, by rw [mul_pow, (mem_rootsOfUnity n.toNat _).mp z.property, ← eqn, hv, one_mul]⟩
      left_inv := fun z => Subtype.ext (div_mul_cancel _ _)
      right_inv := fun z => Subtype.ext (mul_div_cancel_right _ _) }
  exact (Nat.card_congr (e1.trans e2)).trans (Complex.card_rootsOfUnity n.toNat)
