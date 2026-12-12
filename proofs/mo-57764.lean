import OMAStatements.S_mo_57764
import Mathlib

/-!
Every `RingData` is packaged as a Mathlib `Ring` (`Ring.ofMinimalAxioms`), so that the algebraic
identities can be closed by `noncomm_ring`/`abel`. The ideal-power facts are inductions on the
derivations of `IdealPow`. The commutator identity reduces the lower central series and the
Quillen compatibility to multiplicativity of the filtration. For an involution `x`, the element
`a = ι x - 1` satisfies `a = -(1/2) a a`, which pushes it into every power of `I`. The Heisenberg
computations are done coordinatewise.
-/

open OMA.S_mo_57764 in
theorem OMA.solution : type_of% @OMA.S_mo_57764.main := by
  have rf : ∀ (A : Type) (R : RingData A),
      (∀ a, R.mul a R.zero = R.zero) ∧ (∀ a, R.mul R.zero a = R.zero) ∧
      (∀ a x, R.mul a (R.neg x) = R.neg (R.mul a x)) ∧
      (∀ x b, R.mul (R.neg x) b = R.neg (R.mul x b)) := by
    intro A R
    let _ : Ring A := @Ring.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    exact ⟨fun a => mul_zero a, fun a => zero_mul a, fun a x => mul_neg a x,
      fun x b => neg_mul x b⟩
  have fil : ∀ (A : Type) (R : RingData A) (I : A → Prop), TwoSidedIdeal R I →
      (∀ n, IdealPow R I n R.zero) ∧
      (∀ n a x, IdealPow R I n x → IdealPow R I n (R.mul a x)) ∧
      (∀ n x b, IdealPow R I n x → IdealPow R I n (R.mul x b)) ∧
      (∀ n x y, IdealPow R I n x → IdealPow R I n y → IdealPow R I n (R.add x y)) ∧
      (∀ n x, IdealPow R I n x → IdealPow R I n (R.neg x)) ∧
      (∀ n x, IdealPow R I (n + 1) x → IdealPow R I n x) ∧
      (∀ m n x y, IdealPow R I m x → IdealPow R I n y →
        IdealPow R I (m + n) (R.mul x y)) := by
    intro A R I hI
    obtain ⟨mz, zm, mn, nm⟩ := rf A R
    have z : ∀ n, IdealPow R I n R.zero := fun n => by
      cases n with
      | zero => exact .zero_deg _
      | succ k => exact .zero_mem k
    have ad : ∀ n x y, IdealPow R I n x → IdealPow R I n y → IdealPow R I n (R.add x y) := by
      intro n x y hx hy
      cases n with
      | zero => exact .zero_deg _
      | succ k => exact .add hx hy
    have ng : ∀ n x, IdealPow R I n x → IdealPow R I n (R.neg x) := by
      intro n x hx
      cases n with
      | zero => exact .zero_deg _
      | succ k => exact .neg hx
    have ml : ∀ n a x, IdealPow R I n x → IdealPow R I n (R.mul a x) := by
      intro n a x h
      induction h with
      | zero_deg b => exact .zero_deg _
      | zero_mem k => rw [mz]; exact .zero_mem k
      | prod hx hy _ => rw [← R.mul_assoc]; exact .prod (hI.mul_left a hx) hy
      | add _ _ ihu ihv => rw [R.left_distrib]; exact .add ihu ihv
      | neg _ ih => rw [mn]; exact .neg ih
    have mr : ∀ n x b, IdealPow R I n x → IdealPow R I n (R.mul x b) := by
      intro n x b h
      induction h with
      | zero_deg c => exact .zero_deg _
      | zero_mem k => rw [zm]; exact .zero_mem k
      | prod hx _ ih => rw [R.mul_assoc]; exact .prod hx ih
      | add _ _ ihu ihv => rw [R.right_distrib]; exact .add ihu ihv
      | neg _ ih => rw [nm]; exact .neg ih
    have ds : ∀ m x, IdealPow R I m x → ∀ n, m = n + 1 → IdealPow R I n x := by
      intro m x h
      induction h with
      | zero_deg b => intro n hn; omega
      | zero_mem k => intro n _; exact z n
      | @prod k x1 y1 hx _ ih =>
        intro n hn
        cases n with
        | zero => exact .zero_deg _
        | succ j => exact .prod hx (ih j (by omega))
      | add _ _ ihu ihv =>
        intro n hn
        exact ad n _ _ (ihu n hn) (ihv n hn)
      | neg _ ih => intro n hn; exact ng n _ (ih n hn)
    have mu : ∀ m n x y, IdealPow R I m x → IdealPow R I n y →
        IdealPow R I (m + n) (R.mul x y) := by
      intro m n x y hx hy
      induction hx with
      | zero_deg a => rw [Nat.zero_add]; exact ml n a y hy
      | zero_mem k => rw [zm]; exact z _
      | @prod k x1 x2 hx1 _ ih =>
        rw [R.mul_assoc, show k + 1 + n = k + n + 1 by omega]
        exact .prod hx1 ih
      | @add k u v _ _ ihu ihv =>
        rw [R.right_distrib, show k + 1 + n = k + n + 1 by omega]
        rw [show k + 1 + n = k + n + 1 by omega] at ihu ihv
        exact .add ihu ihv
      | @neg k u _ ih =>
        rw [nm, show k + 1 + n = k + n + 1 by omega]
        rw [show k + 1 + n = k + n + 1 by omega] at ih
        exact .neg ih
    exact ⟨z, ml, mr, ad, ng, fun n x h => ds (n + 1) x h n rfl, mu⟩
  have deg1 : ∀ (G A : Type) (gG : Grp G) (R : RingData A) (I : A → Prop)
      (ι : AugGroupMap gG R I) (g : G), IdealPow R I 1 (rsub R (ι.toFun g) R.one) := by
    intro G A gG R I ι g
    have := IdealPow.prod (n := 0) (ι.aug_mem g) (IdealPow.zero_deg (R := R) (I := I) R.one)
    rwa [R.mul_one] at this
  have mulf : ∀ (G A : Type) (gG : Grp G) (R : RingData A) (I : A → Prop)
      (ι : AugGroupMap gG R I) (u v : G),
      rsub R (ι.toFun (gG.mul u v)) R.one =
        R.add (R.mul (rsub R (ι.toFun u) R.one) (ι.toFun v)) (rsub R (ι.toFun v) R.one) := by
    intro G A gG R I ι u v
    let _ : Ring A := @Ring.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    rw [ι.map_mul]
    change ι.toFun u * ι.toFun v - 1 = (ι.toFun u - 1) * ι.toFun v + (ι.toFun v - 1)
    noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R I hI
    obtain ⟨z, ml, mr, ad, ng, ds, mu⟩ := fil A R I hI
    let _ : Ring A := @Ring.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    refine ⟨fun n => ⟨z n, fun {x y} hx hy => ad n x y hx hy, fun {x} hx => ng n x hx,
      fun a {x} hx => ml n a x hx, fun {x} b hx => mr n x b hx⟩, ds, mu, ?_, ?_⟩
    · intro T TS g
      let _ : Add T := ⟨TS.add⟩
      let _ : Zero T := ⟨TS.zero⟩
      let _ : Neg T := ⟨TS.neg⟩
      let iG : AddGroup T := AddGroup.ofLeftAxioms TS.add_assoc TS.zero_add
        (fun x => (TS.add_comm _ _).trans (TS.add_neg x))
      let _ : AddCommGroup T := { iG with add_comm := TS.add_comm }
      have hl : ∀ a b c : A, TS.tmul (a - b) c = TS.tmul a c - TS.tmul b c := fun a b c =>
        map_sub (AddMonoidHom.mk' (fun x => TS.tmul x c) (fun x y => TS.tmul_add_left x y c)) a b
      have hr : ∀ a b c : A, TS.tmul a (b - c) = TS.tmul a b - TS.tmul a c := fun a b c =>
        map_sub (AddMonoidHom.mk' (fun x => TS.tmul a x) (fun x y => TS.tmul_add_right a x y)) b c
      show TS.tmul g g - TS.tmul 1 1 =
        TS.tmul (g - 1) 1 + TS.tmul 1 (g - 1) + TS.tmul (g - 1) (g - 1)
      simp only [hl, hr]
      abel
    · intro G gG ι g h
      have e : rsub R (rsub R (ι.toFun (gG.mul g h)) R.one)
          (R.add (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)) =
          R.mul (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one) := by
        rw [ι.map_mul]
        change ι.toFun g * ι.toFun h - 1 - ((ι.toFun g - 1) + (ι.toFun h - 1)) =
          (ι.toFun g - 1) * (ι.toFun h - 1)
        noncomm_ring
      rw [e]
      exact .prod (ι.aug_mem g) (deg1 G A gG R I ι h)
  · intro G A gG R I hI ι
    obtain ⟨z, ml, mr, ad, ng, ds, mu⟩ := fil A R I hI
    let _ : Ring A := @Ring.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    have inv1 : ∀ g, R.mul (ι.toFun g) (ι.toFun (gG.inv g)) = R.one := fun g => by
      rw [← ι.map_mul, gG.mul_inv, ι.map_one]
    have comm_id : ∀ g h, rsub R (ι.toFun (grpComm gG g h)) R.one =
        R.mul (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
          (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) := by
      intro g h
      simp only [grpComm, ι.map_mul]
      have h1 := inv1 g
      have h2 := inv1 h
      change ι.toFun g * ι.toFun (gG.inv g) = 1 at h1
      change ι.toFun h * ι.toFun (gG.inv h) = 1 at h2
      change ι.toFun g * ι.toFun h * ι.toFun (gG.inv g) * ι.toFun (gG.inv h) - 1 =
        ((ι.toFun g - 1) * (ι.toFun h - 1) - (ι.toFun h - 1) * (ι.toFun g - 1)) *
          (ι.toFun (gG.inv g) * ι.toFun (gG.inv h))
      calc _ = ι.toFun g * ι.toFun h * ι.toFun (gG.inv g) * ι.toFun (gG.inv h) -
            ι.toFun h * (ι.toFun g * ι.toFun (gG.inv g)) * ι.toFun (gG.inv h) := by
            rw [h1, mul_one, h2]
        _ = _ := by noncomm_ring
    have lc : ∀ n g, LowerCentral gG n g → 1 ≤ n → DimSubgroup ι n g := by
      intro n g hlc
      induction hlc with
      | deg_one g => intro _; exact deg1 G A gG R I ι g
      | one_mem k =>
        intro _
        unfold DimSubgroup rsub
        rw [ι.map_one, R.add_neg]
        exact z _
      | @comm k g h hh ih =>
        intro _
        unfold DimSubgroup
        rw [comm_id]
        cases k with
        | zero => nomatch hh
        | succ j =>
          have h1 := mu 1 (j + 1) _ _ (deg1 G A gG R I ι g) (ih (by omega))
          have h2 := mu (j + 1) 1 _ _ (ih (by omega)) (deg1 G A gG R I ι g)
          rw [show 1 + (j + 1) = j + 1 + 1 by omega] at h1
          exact mr _ _ _ (ad _ _ _ h1 (ng _ _ h2))
      | @mul k u v _ _ ihu ihv =>
        intro _
        unfold DimSubgroup
        rw [mulf G A gG R I ι u v]
        exact ad _ _ _ (mr _ _ _ (ihu (by omega))) (ihv (by omega))
      | @inv k u _ ih =>
        intro _
        unfold DimSubgroup
        have e : rsub R (ι.toFun (gG.inv u)) R.one =
            R.neg (R.mul (rsub R (ι.toFun u) R.one) (ι.toFun (gG.inv u))) := by
          have h1 := inv1 u
          change ι.toFun u * ι.toFun (gG.inv u) = 1 at h1
          change ι.toFun (gG.inv u) - 1 = -((ι.toFun u - 1) * ι.toFun (gG.inv u))
          rw [sub_mul, h1, one_mul]
          abel
        rw [e]
        exact ng _ _ (mr _ _ _ (ih (by omega)))
    refine ⟨comm_id, fun n g hn h => lc n g h hn, ?_⟩
    intro m n g h hg hh
    have e : rsub R (rsub R (ι.toFun (grpComm gG g h)) R.one)
        (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)) =
        R.mul (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
          (rsub R (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) R.one) := by
      rw [comm_id]
      generalize ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one) = C
      generalize ι.toFun (gG.mul (gG.inv g) (gG.inv h)) = c
      change C * c - C = C * (c - 1)
      noncomm_ring
    rw [e]
    have h1 := mu m n _ _ hg hh
    have h2 := mu n m _ _ hh hg
    rw [Nat.add_comm n m] at h2
    exact mu (m + n) 1 _ _ (ad _ _ _ h1 (ng _ _ h2)) (deg1 G A gG R I ι _)
  · intro G A gG R I hI ι half hhalf
    obtain ⟨z, ml, mr, ad, ng, ds, mu⟩ := fil A R I hI
    let _ : Ring A := @Ring.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc
      R.one_mul R.mul_one R.left_distrib R.right_distrib
    have key : ∀ x, gG.mul x x = gG.one → rsub R (ι.toFun x) R.one =
        R.neg (R.mul half (R.mul (rsub R (ι.toFun x) R.one) (rsub R (ι.toFun x) R.one))) := by
      intro x hx
      have h1 : R.mul (ι.toFun x) (ι.toFun x) = R.one := by rw [← ι.map_mul, hx, ι.map_one]
      have h2 := hhalf
      generalize ι.toFun x = a at h1 ⊢
      change a * a = 1 at h1
      change half * (1 + 1) = 1 at h2
      change a - 1 = -(half * ((a - 1) * (a - 1)))
      have e : (a - 1) * (a - 1) = -((1 + 1) * (a - 1)) := by
        calc (a - 1) * (a - 1) = a * a - (1 + 1) * a + 1 := by noncomm_ring
          _ = _ := by rw [h1]; noncomm_ring
      rw [e, mul_neg, neg_neg, ← mul_assoc, h2, one_mul]
    have invol : ∀ x, gG.mul x x = gG.one → ∀ m, 1 ≤ m → DimSubgroup ι m x := by
      intro x hx m hm
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact deg1 G A gG R I ι x
        | succ j =>
          have ih' := ih (by omega)
          unfold DimSubgroup at ih' ⊢
          rw [key x hx]
          exact ng _ _ (ml _ half _ (.prod (ι.aug_mem x) ih'))
    refine ⟨invol, fun g hg => ?_⟩
    induction hg with
    | one =>
      unfold DimSubgroup rsub
      rw [ι.map_one, R.add_neg]
      exact z 2
    | invol hx => exact invol _ hx 2 (by norm_num)
    | @mul u v _ _ ihu ihv =>
      unfold DimSubgroup
      rw [mulf G A gG R I ι u v]
      exact ad _ _ _ (mr _ _ _ ihu) ihv
  · have hc : grpComm heisGrp heisX heisY = heisZ := rfl
    have gen : ∀ n g, LowerCentral heisGrp n g →
        (2 ≤ n → g.a = 0 ∧ g.b = 0) ∧ (3 ≤ n → g = heisGrp.one) := by
      intro n g hlc
      induction hlc with
      | deg_one g => exact ⟨fun h => by omega, fun h => by omega⟩
      | one_mem k => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
      | @comm k g h _ ih =>
        refine ⟨fun _ => ?_, fun hk => ?_⟩
        · obtain ⟨a1, b1, c1⟩ := g
          obtain ⟨a2, b2, c2⟩ := h
          simp only [grpComm, heisGrp]
          constructor <;> ring
        · obtain ⟨ha, hb⟩ := ih.1 (by omega)
          obtain ⟨a1, b1, c1⟩ := g
          obtain ⟨a2, b2, c2⟩ := h
          simp only at ha hb
          subst ha hb
          simp only [grpComm, heisGrp, Heis.mk.injEq]
          refine ⟨by ring, by ring, by ring⟩
      | @mul k u v _ _ ihu ihv =>
        refine ⟨fun hk => ?_, fun hk => ?_⟩
        · obtain ⟨h1, h2⟩ := ihu.1 hk
          obtain ⟨h3, h4⟩ := ihv.1 hk
          exact ⟨show u.a + v.a = 0 by omega, show u.b + v.b = 0 by omega⟩
        · rw [ihu.2 hk, ihv.2 hk]
          rfl
      | @inv k u _ ih =>
        refine ⟨fun hk => ?_, fun hk => ?_⟩
        · obtain ⟨h1, h2⟩ := ih.1 hk
          exact ⟨show -u.a = 0 by omega, show -u.b = 0 by omega⟩
        · rw [ih.2 hk]
          rfl
    refine ⟨hc, fun h => absurd (congrArg Heis.c h) (by decide), ?_, fun g h => (gen 3 g h).2 le_rfl⟩
    have := LowerCentral.comm (gG := heisGrp) (n := 1) (g := heisX) (LowerCentral.deg_one heisY)
    rw [hc] at this
    exact this
