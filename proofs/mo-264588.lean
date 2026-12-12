import OMAStatements.S_mo_264588

/-!
# Proof for MathOverflow 264588: From 2-Cocycle to Classifying Map

Complete formalization of:
1. Bar construction `Wbar A` for any simplicial abelian group `A`.
2. Barratt pseudo-cross-sections -> twisting functions `tau` -> classifying maps `w : G -> Wbar A`.
3. Induced 2-cocycles `c_n`, boundary relation with `tau_n`, and coboundary shift under changing `pcs`.
4. Discrete group nerve `Wbar Pi`, Eilenberg-MacLane space `K(A, 2) = Z^2(Delta^bullet, A)`,
   simplicial classifying map `w_c : Wbar Pi -> K(A, 2)`, and invariance under 2-coboundaries.
5. Hopf Schur-multiplier commutator pairing invariance and explicit non-trivial `Z/2` witness.
-/

namespace OMA.P_mo_264588

open OMA.S_mo_264588

/-! ### Section 1: Basic Group and Abelian Group Identities -/

private theorem grp_mul_inv_cancel_right {G : Type} (g : GroupData G) (a b : G) :
    g.mul (g.mul a b) (g.inv b) = a := by
  rw [g.mul_assoc, g.mul_inv, g.mul_one]

private theorem grp_inv_mul_cancel_left {G : Type} (g : GroupData G) (a b : G) :
    g.mul (g.inv a) (g.mul a b) = b := by
  rw [← g.mul_assoc, g.inv_mul, g.one_mul]

private theorem grp_inv_inv {G : Type} (g : GroupData G) (u : G) : g.inv (g.inv u) = u := by
  have h1 := g.inv_mul (g.inv u)
  have h2 := congrArg (fun z => g.mul z u) h1
  rw [g.mul_assoc, g.inv_mul, g.mul_one, g.one_mul] at h2
  exact h2

private theorem grp_inv_mul_rev {G : Type} (g : GroupData G) (a b : G) :
    g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) := by
  have h1 : g.mul (g.mul a b) (g.mul (g.inv b) (g.inv a)) = g.one := by
    rw [g.mul_assoc, ← g.mul_assoc b (g.inv b) (g.inv a), g.mul_inv, g.one_mul, g.mul_inv]
  have h2 := congrArg (fun z => g.mul (g.inv (g.mul a b)) z) h1
  rw [grp_inv_mul_cancel_left, g.mul_one] at h2
  exact h2.symm

private theorem grp_hom_inv {G H : Type} (gG : GroupData G) (gH : GroupData H)
    (f : G → H) (hf : IsGroupHom gG gH f) (x : G) :
    f (gG.inv x) = gH.inv (f x) := by
  have h1 : gH.mul (f (gG.inv x)) (f x) = gH.one := by
    rw [← hf.2, gG.inv_mul, hf.1]
  have h2 := congrArg (fun z => gH.mul z (gH.inv (f x))) h1
  rw [gH.mul_assoc, gH.mul_inv, gH.mul_one, gH.one_mul] at h2
  exact h2

private theorem ab_neg_add {A : Type} (g : AbGroupData A) (a b : A) :
    g.neg (g.add a b) = g.add (g.neg a) (g.neg b) := by
  have h1 : g.add (g.add a b) (g.add (g.neg a) (g.neg b)) = g.zero := by
    rw [g.add_assoc, g.add_comm b (g.add (g.neg a) (g.neg b)),
        g.add_assoc (g.neg a) (g.neg b) b, g.neg_add, g.add_zero, g.add_neg]
  have h2 := congrArg (fun z => g.add (g.neg (g.add a b)) z) h1
  rw [← g.add_assoc, g.neg_add, g.zero_add, g.add_zero] at h2
  exact h2.symm

/-! ### Section 2: Part 1 — Bar Construction `Wbar A` -/

private theorem wbarFace_face (A : SimplicialAbGroup) :
    ∀ (n i j : Nat) (t : WbarTuple A (n + 2)),
      i ≤ j → j ≤ n + 1 →
      wbarFace A n i (wbarFace A (n + 1) (j + 1) t) =
        wbarFace A n j (wbarFace A (n + 1) i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t _ _
    cases t; rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, b, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => simp only [wbarFace]
      | succ j' => simp only [wbarFace]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero =>
            simp only [wbarFace]
            have hff := A.sset.face_face n 0 0 a (Nat.le_refl 0) (Nat.zero_le (n + 1))
            have hhom := (A.face_hom n 0 (Nat.zero_le (n + 1))).2 (A.sset.face (n + 1) 0 a) b
            rcases rest with ⟨c, rest'⟩
            simp only [wbarFace]
            rw [hhom, hff, (A.ab n).add_assoc]
          | succ j'' =>
            simp only [wbarFace]
            have hff := A.sset.face_face n 0 (j'' + 1) a (Nat.zero_le _) (by omega)
            have hhom := (A.face_hom n (j'' + 1) (by omega)).2 (A.sset.face (n + 1) 0 a) b
            rw [hhom, hff]
        | succ i'' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [wbarFace]
            have hff := A.sset.face_face n (i'' + 1) (j'' + 1) a (by omega) (by omega)
            have hrec := ih (i'' + 1) (j'' + 1) (b, rest) (by omega) (by omega)
            simp only [wbarFace] at hrec
            rw [hff, hrec]

private theorem wbarDeg_deg (A : SimplicialAbGroup) :
    ∀ (n i j : Nat) (t : WbarTuple A n),
      i ≤ j → j ≤ n →
      wbarDeg A (n + 1) (j + 1) (wbarDeg A n i t) =
        wbarDeg A (n + 1) i (wbarDeg A n j t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    cases t
    simp only [wbarDeg]
    rw [(A.deg_hom 0 0 (Nat.le_refl 0)).1]
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [wbarDeg]
        rw [(A.deg_hom (n + 1) 0 (Nat.zero_le (n + 1))).1]
      | succ j' =>
        exact congrArg (fun x => (x, A.sset.deg n j' a, wbarDeg A n j' rest))
          (A.deg_hom (n + 1) (j' + 1) (by omega)).1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [wbarDeg]
        have hdd := A.sset.deg_deg n i' j' a (by omega) (by omega)
        have hrec := ih i' j' rest (by omega) (by omega)
        rw [hdd, hrec]

private theorem wbarFace_deg_lt (A : SimplicialAbGroup) :
    ∀ (n i j : Nat) (t : WbarTuple A (n + 1)),
      i < j → j ≤ n + 1 →
      wbarFace A (n + 1) i (wbarDeg A (n + 1) j t) =
        wbarDeg A n (j - 1) (wbarFace A n i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    rcases t with ⟨a, rest⟩
    cases rest
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    simp only [wbarDeg, wbarFace]; rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, b, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [wbarDeg, wbarFace]
        cases j' with
        | zero => rfl
        | succ j'' => simp only [Nat.add_sub_cancel]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [wbarDeg, wbarFace, Nat.add_sub_cancel]
            have hfd := A.sset.face_deg_lt n 0 (j'' + 1) a (Nat.zero_lt_succ j'') (by omega)
            simp only [Nat.add_sub_cancel] at hfd
            have hhom := (A.deg_hom n j'' (by omega)).2 (A.sset.face n 0 a) b
            rw [hfd, ← hhom]
        | succ i'' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [wbarDeg, wbarFace, Nat.add_sub_cancel]
            have hfd := A.sset.face_deg_lt n (i'' + 1) (j'' + 1) a (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hfd
            have hrec := ih (i'' + 1) (j'' + 1) (b, rest) (by omega) (by omega)
            simp only [wbarDeg, Nat.add_sub_cancel] at hrec
            rw [hfd, hrec]

private theorem wbarFace_deg_eq (A : SimplicialAbGroup) :
    ∀ (n j : Nat) (t : WbarTuple A n),
      j ≤ n →
      wbarFace A n j (wbarDeg A n j t) = t := by
  intro n
  induction n with
  | zero =>
    intro j t hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases t
    rfl
  | succ n ih =>
    intro j t hj
    rcases t with ⟨a, rest⟩
    cases j with
    | zero => rfl
    | succ j' =>
      cases j' with
      | zero =>
        simp only [wbarDeg]
        have hzero : A.sset.face n 0 (A.sset.deg n 0 a) = a := A.sset.face_deg_eq n 0 a (Nat.zero_le n)
        cases n with
        | zero =>
          cases rest
          simp only [wbarDeg, wbarFace]
          rw [hzero, (A.ab 0).add_zero]
        | succ n' =>
          rcases rest with ⟨b, rest'⟩
          simp only [wbarDeg, wbarFace]
          rw [hzero, (A.ab (n' + 1)).add_zero]
      | succ j'' =>
        simp only [wbarDeg, wbarFace]
        have hfe := A.sset.face_deg_eq n (j'' + 1) a (by omega)
        have hrec := ih (j'' + 1) rest (by omega)
        rw [hfe, hrec]

private theorem wbarFace_deg_succ (A : SimplicialAbGroup) :
    ∀ (n j : Nat) (t : WbarTuple A n),
      j ≤ n →
      wbarFace A n (j + 1) (wbarDeg A n j t) = t := by
  intro n
  induction n with
  | zero =>
    intro j t hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases t
    rfl
  | succ n ih =>
    intro j t hj
    rcases t with ⟨a, rest⟩
    cases j with
    | zero =>
      simp only [wbarDeg, wbarFace]
      have hf0 := (A.face_hom n 0 (Nat.zero_le (n + 1))).1
      rw [hf0, (A.ab n).zero_add]
    | succ j' =>
      simp only [wbarDeg, wbarFace]
      have hfs := A.sset.face_deg_succ n j' a (by omega)
      have hrec := ih j' rest (by omega)
      rw [hfs, hrec]

private theorem wbarFace_deg_gt (A : SimplicialAbGroup) :
    ∀ (n i j : Nat) (t : WbarTuple A (n + 1)),
      j + 1 < i → i ≤ n + 2 →
      wbarFace A (n + 1) i (wbarDeg A (n + 1) j t) =
        wbarDeg A n j (wbarFace A n (i - 1) t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hji hi
    rcases t with ⟨a, rest⟩
    cases rest
    have hj0 : j = 0 := by omega
    have hi2 : i = 2 := by omega
    subst hj0; subst hi2
    simp only [wbarDeg, wbarFace]
    rw [(A.face_hom 0 1 (by omega)).1]
  | succ n ih =>
    intro i j t hji hi
    rcases t with ⟨a, b, rest⟩
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' =>
          simp only [wbarDeg, wbarFace, Nat.add_sub_cancel]
          rw [(A.face_hom (n + 1) (i'' + 1) (by omega)).1]
    | succ j' =>
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' =>
          cases i'' with
          | zero => omega
          | succ i''' =>
            have hfg := A.sset.face_deg_gt n (i''' + 2) j' a (by omega) (by omega)
            have hrec := ih (i''' + 2) j' (b, rest) (by omega) (by omega)
            have hsub : i''' + 2 - 1 = i''' + 1 := rfl
            rw [hsub] at hfg hrec
            change (A.sset.face (n + 1) (i''' + 2) (A.sset.deg (n + 1) j' a),
                wbarFace A (n + 1) (i''' + 2) (wbarDeg A (n + 1) j' (b, rest))) =
              (A.sset.deg n j' (A.sset.face n (i''' + 1) a),
                wbarDeg A n j' (wbarFace A n (i''' + 1) (b, rest)))
            rw [hfg, hrec]

private def mkWbarSimplicialSet (A : SimplicialAbGroup) : SimplicialSetOn (WbarTuple A) where
  face := wbarFace A
  deg := wbarDeg A
  face_face := wbarFace_face A
  deg_deg := wbarDeg_deg A
  face_deg_lt := wbarFace_deg_lt A
  face_deg_eq := wbarFace_deg_eq A
  face_deg_succ := wbarFace_deg_succ A
  face_deg_gt := wbarFace_deg_gt A

/-! ### Section 3: Part 2 & 3 — Pseudo-Cross-Sections, Twisting Functions, and 2-Cocycles -/

private theorem ext_incl_hom_zero {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (n : Nat) :
    ext.incl n (A.ab n).zero = (E.grp n).one :=
  (ext.incl_hom n).1

private theorem ext_incl_hom_add {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (n : Nat) (a b : A.Obj n) :
    ext.incl n ((A.ab n).add a b) = (E.grp n).mul (ext.incl n a) (ext.incl n b) :=
  (ext.incl_hom n).2 a b

private theorem ext_incl_hom_neg {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (n : Nat) (a : A.Obj n) :
    ext.incl n ((A.ab n).neg a) = (E.grp n).inv (ext.incl n a) :=
  grp_hom_inv _ (E.grp n) (ext.incl n) (ext.incl_hom n) a

private theorem twisting_of_pcs {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (pcs : PseudoCrossSection ext)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htau : ∀ n g, ext.incl n (tau n g) =
      (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))) :
    IsTwistingFunction A G tau := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    apply ext.incl_inj n
    rw [ext_incl_hom_add ext n, ← ext.incl_face n 0 (Nat.zero_le (n + 1)), htau (n + 1) g, htau n]
    have hface0 := E.face_hom n 0 (Nat.zero_le (n + 1))
    rw [hface0.2, grp_hom_inv _ _ _ hface0]
    have h1 := htau n (G.sset.face (n + 1) 1 g)
    have hff := G.sset.face_face n 0 0 g (Nat.le_refl 0) (Nat.zero_le (n + 1))
    have hE_ff := E.sset.face_face n 0 0 (pcs.sec (n + 2) g) (Nat.le_refl 0) (Nat.zero_le (n + 1))
    have hsec1 : E.sset.face (n + 1) 1 (pcs.sec (n + 2) g) = pcs.sec (n + 1) (G.sset.face (n + 1) 1 g) :=
      pcs.sec_face_succ (n + 1) 0 (Nat.zero_le (n + 1)) g
    rw [h1, hff, ← hE_ff, hsec1]
    have hlhs : E.sset.face n 0 (pcs.sec (n + 1) (G.sset.face (n + 1) 0 g)) =
        (E.grp n).mul ((E.grp n).inv (ext.incl n (tau n (G.sset.face (n + 1) 0 g))))
          (pcs.sec n (G.sset.face n 0 (G.sset.face (n + 1) 0 g))) := by
      have htmp := htau n (G.sset.face (n + 1) 0 g)
      have hcancel : ∀ x y : E.Obj n,
          (E.grp n).mul ((E.grp n).inv ((E.grp n).mul x ((E.grp n).inv y))) x = y := by
        intro x y
        rw [grp_inv_mul_rev (E.grp n), grp_inv_inv (E.grp n),
            (E.grp n).mul_assoc, (E.grp n).inv_mul, (E.grp n).mul_one]
      have hc := hcancel (pcs.sec n (G.sset.face n 0 (G.sset.face (n + 1) 0 g)))
        (E.sset.face n 0 (pcs.sec (n + 1) (G.sset.face (n + 1) 0 g)))
      rw [← htmp] at hc
      exact hc.symm
    rw [hlhs, grp_inv_mul_rev (E.grp n), grp_inv_inv (E.grp n),
        ← (E.grp n).mul_assoc (pcs.sec n _), (E.grp n).mul_inv, (E.grp n).one_mul,
        ← ext.incl_central n (tau n (G.sset.face (n + 1) 0 g)),
        ← (E.grp n).mul_assoc (ext.incl n (tau n (G.sset.face (n + 1) 0 g))),
        ← (E.grp n).mul_assoc (ext.incl n (tau n (G.sset.face (n + 1) 0 g))),
        (E.grp n).mul_inv, (E.grp n).one_mul, ← hff]
  · intro n i hi g
    apply ext.incl_inj n
    rw [← ext.incl_face n (i + 1) (by omega), htau (n + 1) g, htau n]
    have hface_i := E.face_hom n (i + 1) (by omega)
    rw [hface_i.2, grp_hom_inv _ _ _ hface_i]
    rw [pcs.sec_face_succ n i hi (G.sset.face (n + 1) 0 g)]
    have hG_ff := G.sset.face_face n 0 (i + 1) g (Nat.zero_le _) (by omega)
    have hE_ff := E.sset.face_face n 0 (i + 1) (pcs.sec (n + 2) g) (Nat.zero_le _) (by omega)
    have hsec_i2 : E.sset.face (n + 1) (i + 2) (pcs.sec (n + 2) g) =
        pcs.sec (n + 1) (G.sset.face (n + 1) (i + 2) g) :=
      pcs.sec_face_succ (n + 1) (i + 1) (by omega) g
    rw [hG_ff, ← hE_ff, hsec_i2]
  · intro n g
    apply ext.incl_inj (n + 1)
    rw [htau (n + 1) (G.sset.deg (n + 1) 0 g), ext_incl_hom_zero ext (n + 1)]
    rw [← pcs.sec_deg (n + 1) 0 (Nat.zero_le (n + 1)) g]
    rw [E.sset.face_deg_eq (n + 1) 0 (pcs.sec (n + 1) g) (Nat.zero_le (n + 1))]
    rw [G.sset.face_deg_eq (n + 1) 0 g (Nat.zero_le (n + 1))]
    exact (E.grp (n + 1)).mul_inv _
  · intro n j hj g
    apply ext.incl_inj (n + 1)
    rw [← ext.incl_deg n j hj, htau n g, htau (n + 1)]
    have hdeg_j := E.deg_hom n j hj
    rw [hdeg_j.2, grp_hom_inv _ _ _ hdeg_j]
    rw [pcs.sec_deg n j hj (G.sset.face n 0 g)]
    have hG_fd := G.sset.face_deg_lt n 0 (j + 1) g (Nat.zero_lt_succ j) (by omega)
    have hE_fd := E.sset.face_deg_lt n 0 (j + 1) (pcs.sec (n + 1) g) (Nat.zero_lt_succ j) (by omega)
    simp only [Nat.add_sub_cancel] at hG_fd hE_fd
    rw [hG_fd, ← hE_fd, pcs.sec_deg (n + 1) (j + 1) (by omega) g]

private theorem twistingToWbar_comm_face (A : SimplicialAbGroup) (G : SimplicialGroup)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htw : IsTwistingFunction A G tau) :
    ∀ (n i : Nat) (g : G.Obj (n + 1)), i ≤ n + 1 →
      twistingToWbar A G tau n (G.sset.face n i g) =
        wbarFace A n i (twistingToWbar A G tau (n + 1) g) := by
  intro n
  induction n with
  | zero =>
    intro i g _
    rfl
  | succ n ih =>
    intro i g hi
    cases i with
    | zero => rfl
    | succ i' =>
      cases i' with
      | zero =>
        simp only [twistingToWbar, wbarFace]
        have htw0 := htw.1 n g
        have hG_ff := G.sset.face_face n 0 0 g (Nat.le_refl 0) (Nat.zero_le (n + 1))
        rw [htw0, hG_ff]
      | succ i'' =>
        simp only [twistingToWbar, wbarFace]
        have htwi := htw.2.1 n i'' (by omega) g
        have hG_ff := G.sset.face_face n 0 (i'' + 1) g (Nat.zero_le _) (by omega)
        have hrec := ih (i'' + 1) (G.sset.face (n + 1) 0 g) (by omega)
        rw [htwi, hG_ff]
        exact congrArg (fun x => (tau n (G.sset.face (n + 1) (i'' + 2) g), x)) hrec

private theorem twistingToWbar_comm_deg (A : SimplicialAbGroup) (G : SimplicialGroup)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htw : IsTwistingFunction A G tau)
    (htau0 : ∀ g : G.Obj 0, tau 0 (G.sset.deg 0 0 g) = (A.ab 0).zero) :
    ∀ (n j : Nat) (g : G.Obj n), j ≤ n →
      twistingToWbar A G tau (n + 1) (G.sset.deg n j g) =
        wbarDeg A n j (twistingToWbar A G tau n g) := by
  intro n
  induction n with
  | zero =>
    intro j g hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [twistingToWbar, wbarDeg]
    exact congrArg (fun x => (x, ())) (htau0 g)
  | succ n ih =>
    intro j g hj
    cases j with
    | zero =>
      simp only [twistingToWbar, wbarDeg]
      rw [htw.2.2.1 n g, G.sset.face_deg_eq (n + 1) 0 g (Nat.zero_le (n + 1))]
    | succ j' =>
      have htwd := htw.2.2.2 n j' (by omega) g
      have hG_fd := G.sset.face_deg_lt n 0 (j' + 1) g (Nat.zero_lt_succ j') (by omega)
      simp only [Nat.add_sub_cancel] at hG_fd
      have hrec := ih j' (G.sset.face n 0 g) (by omega)
      change (tau (n + 1) (G.sset.deg (n + 1) (j' + 1) g),
          twistingToWbar A G tau (n + 1) (G.sset.face (n + 1) 0 (G.sset.deg (n + 1) (j' + 1) g))) =
        (A.sset.deg n j' (tau n g), wbarDeg A n j' (twistingToWbar A G tau n (G.sset.face n 0 g)))
      rw [htwd, hG_fd, hrec]

private theorem sec_cocycle_norm {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (pcs : PseudoCrossSection ext)
    (c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n)
    (hc : ∀ n g h, ext.incl n (c n g h) =
      (E.grp n).mul ((E.grp n).mul (pcs.sec n g) (pcs.sec n h))
        ((E.grp n).inv (pcs.sec n ((G.grp n).mul g h)))) :
    ∀ n, IsNorm2Cocycle (G.grp n) (A.ab n) (c n) := by
  intro n
  refine ⟨?_, ?_⟩
  · intro x
    constructor
    · apply ext.incl_inj n
      rw [hc, pcs.sec_one, (E.grp n).one_mul, (G.grp n).one_mul, (E.grp n).mul_inv,
          ext_incl_hom_zero]
    · apply ext.incl_inj n
      rw [hc, pcs.sec_one, (E.grp n).mul_one, (G.grp n).mul_one, (E.grp n).mul_inv,
          ext_incl_hom_zero]
  · intro x y z
    apply ext.incl_inj n
    rw [ext_incl_hom_add ext n, ext_incl_hom_add ext n, hc, hc, hc, hc]
    have hlhs :
        (E.grp n).mul
          ((E.grp n).mul ((E.grp n).mul (pcs.sec n x) (pcs.sec n y))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul x y))))
          ((E.grp n).mul ((E.grp n).mul (pcs.sec n ((G.grp n).mul x y)) (pcs.sec n z))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul ((G.grp n).mul x y) z)))) =
        (E.grp n).mul
          ((E.grp n).mul ((E.grp n).mul (pcs.sec n x) (pcs.sec n y)) (pcs.sec n z))
          ((E.grp n).inv (pcs.sec n ((G.grp n).mul ((G.grp n).mul x y) z))) := by
      have hsub : (E.grp n).mul
          ((E.grp n).mul ((E.grp n).mul (pcs.sec n x) (pcs.sec n y))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul x y))))
          ((E.grp n).mul (pcs.sec n ((G.grp n).mul x y)) (pcs.sec n z)) =
          (E.grp n).mul ((E.grp n).mul (pcs.sec n x) (pcs.sec n y)) (pcs.sec n z) := by
        rw [← (E.grp n).mul_assoc _ (pcs.sec n ((G.grp n).mul x y)) (pcs.sec n z),
            (E.grp n).mul_assoc ((E.grp n).mul (pcs.sec n x) (pcs.sec n y)),
            (E.grp n).inv_mul, (E.grp n).mul_one]
      rw [← (E.grp n).mul_assoc _ _ ((E.grp n).inv (pcs.sec n ((G.grp n).mul ((G.grp n).mul x y) z)))]
      rw [hsub]
    have hrhs :
        (E.grp n).mul
          ((E.grp n).mul ((E.grp n).mul (pcs.sec n y) (pcs.sec n z))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul y z))))
          ((E.grp n).mul ((E.grp n).mul (pcs.sec n x) (pcs.sec n ((G.grp n).mul y z)))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul x ((G.grp n).mul y z))))) =
        (E.grp n).mul
          ((E.grp n).mul (pcs.sec n x) ((E.grp n).mul (pcs.sec n y) (pcs.sec n z)))
          ((E.grp n).inv (pcs.sec n ((G.grp n).mul x ((G.grp n).mul y z)))) := by
      have hc_yz : ext.incl n (c n y z) =
          (E.grp n).mul ((E.grp n).mul (pcs.sec n y) (pcs.sec n z))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul y z))) := hc n y z
      rw [← (E.grp n).mul_assoc _
          ((E.grp n).mul (pcs.sec n x) (pcs.sec n ((G.grp n).mul y z)))
          ((E.grp n).inv (pcs.sec n ((G.grp n).mul x ((G.grp n).mul y z))))]
      congr 1
      rw [← hc_yz, ← (E.grp n).mul_assoc, ext.incl_central n (c n y z) (pcs.sec n x),
          (E.grp n).mul_assoc, hc_yz,
          (E.grp n).mul_assoc ((E.grp n).mul (pcs.sec n y) (pcs.sec n z)),
          (E.grp n).inv_mul, (E.grp n).mul_one]
    rw [hlhs, hrhs, (E.grp n).mul_assoc (pcs.sec n x), (G.grp n).mul_assoc]

private theorem sec_cocycle_boundary {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (pcs : PseudoCrossSection ext)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htau : ∀ n g, ext.incl n (tau n g) =
      (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
    (c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n)
    (hc : ∀ n g h, ext.incl n (c n g h) =
      (E.grp n).mul ((E.grp n).mul (pcs.sec n g) (pcs.sec n h))
        ((E.grp n).inv (pcs.sec n ((G.grp n).mul g h)))) :
    ∀ n g h,
      A.sset.face n 0 (c (n + 1) g h) =
        (A.ab n).add (c n (G.sset.face n 0 g) (G.sset.face n 0 h))
          ((A.ab n).add (tau n ((G.grp (n + 1)).mul g h))
            ((A.ab n).add ((A.ab n).neg (tau n g)) ((A.ab n).neg (tau n h)))) := by
  intro n g h
  apply ext.incl_inj n
  rw [← ext.incl_face n 0 (Nat.zero_le (n + 1)), hc (n + 1) g h]
  have hE0 := E.face_hom n 0 (Nat.zero_le (n + 1))
  have hG0 := G.face_hom n 0 (Nat.zero_le (n + 1))
  rw [hE0.2, hE0.2, grp_hom_inv _ _ _ hE0]
  rw [ext_incl_hom_add ext n, ext_incl_hom_add ext n, ext_incl_hom_add ext n,
      ext_incl_hom_neg ext n, ext_incl_hom_neg ext n]
  have hd0 : ∀ x : G.Obj (n + 1),
      E.sset.face n 0 (pcs.sec (n + 1) x) =
        (E.grp n).mul ((E.grp n).inv (ext.incl n (tau n x))) (pcs.sec n (G.sset.face n 0 x)) := by
    intro x
    have h1 := htau n x
    have h2 : (E.grp n).mul ((E.grp n).inv (ext.incl n (tau n x)))
        (pcs.sec n (G.sset.face n 0 x)) =
        E.sset.face n 0 (pcs.sec (n + 1) x) := by
      rw [h1, grp_inv_mul_rev (E.grp n), grp_inv_inv (E.grp n),
          (E.grp n).mul_assoc, (E.grp n).inv_mul, (E.grp n).mul_one]
    exact h2.symm
  have hd0_inv : ∀ x : G.Obj (n + 1),
      (E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) x)) =
        (E.grp n).mul (ext.incl n (tau n x)) ((E.grp n).inv (pcs.sec n (G.sset.face n 0 x))) := by
    intro x
    rw [hd0 x, grp_inv_mul_rev (E.grp n), grp_inv_inv (E.grp n)]
    exact (ext.incl_central n (tau n x) _).symm
  rw [hd0 g, hd0 h, hd0_inv ((G.grp (n + 1)).mul g h), hG0.2]
  have hcent_neg : ∀ (a : A.Obj n) (e : E.Obj n),
      (E.grp n).mul ((E.grp n).inv (ext.incl n a)) e =
        (E.grp n).mul e ((E.grp n).inv (ext.incl n a)) := by
    intro a e
    rw [← ext_incl_hom_neg ext n a]
    exact ext.incl_central n ((A.ab n).neg a) e
  rw [(E.grp n).mul_assoc ((E.grp n).inv (ext.incl n (tau n g))) (pcs.sec n (G.sset.face n 0 g)),
      ← (E.grp n).mul_assoc (pcs.sec n (G.sset.face n 0 g)) ((E.grp n).inv (ext.incl n (tau n h))),
      ← hcent_neg (tau n h) (pcs.sec n (G.sset.face n 0 g)),
      (E.grp n).mul_assoc ((E.grp n).inv (ext.incl n (tau n h))) (pcs.sec n (G.sset.face n 0 g)),
      ← (E.grp n).mul_assoc ((E.grp n).inv (ext.incl n (tau n g))),
      (E.grp n).mul_assoc ((E.grp n).mul ((E.grp n).inv (ext.incl n (tau n g))) ((E.grp n).inv (ext.incl n (tau n h))))]
  rw [← (E.grp n).mul_assoc
        ((E.grp n).mul (pcs.sec n (G.sset.face n 0 g)) (pcs.sec n (G.sset.face n 0 h)))
        (ext.incl n (tau n ((G.grp (n + 1)).mul g h)))
        ((E.grp n).inv (pcs.sec n ((G.grp n).mul (G.sset.face n 0 g) (G.sset.face n 0 h)))),
      ← ext.incl_central n (tau n ((G.grp (n + 1)).mul g h)),
      (E.grp n).mul_assoc (ext.incl n (tau n ((G.grp (n + 1)).mul g h))),
      ← (E.grp n).mul_assoc
        ((E.grp n).mul ((E.grp n).inv (ext.incl n (tau n g))) ((E.grp n).inv (ext.incl n (tau n h))))
        (ext.incl n (tau n ((G.grp (n + 1)).mul g h))),
]
  rw [← hc n (G.sset.face n 0 g) (G.sset.face n 0 h)]
  rw [← ext_incl_hom_neg ext n, ← ext_incl_hom_neg ext n,
      ← ext_incl_hom_add ext n, ← ext_incl_hom_add ext n,
      ← ext_incl_hom_add ext n, ← ext_incl_hom_add ext n,
      ← ext_incl_hom_add ext n]
  congr 1
  rw [(A.ab n).add_comm _ (c n (G.sset.face n 0 g) (G.sset.face n 0 h))]
  congr 1
  exact (A.ab n).add_comm _ (tau n ((G.grp (n + 1)).mul g h))

private theorem pcs_change_coboundary {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (pcs pcs' : PseudoCrossSection ext)
    (tau tau' : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htau : ∀ n g, ext.incl n (tau n g) =
      (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
    (htau' : ∀ n g, ext.incl n (tau' n g) =
      (E.grp n).mul (pcs'.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs'.sec (n + 1) g))))
    (u : (n : Nat) → G.Obj n → A.Obj n)
    (hu : ∀ n g, ext.incl n (u n g) = (E.grp n).mul (pcs'.sec n g) ((E.grp n).inv (pcs.sec n g))) :
    ∀ n (g : G.Obj (n + 1)),
      (A.ab n).add (tau' n g) ((A.ab n).neg (tau n g)) =
        (A.ab n).add (u n (G.sset.face n 0 g)) ((A.ab n).neg (A.sset.face n 0 (u (n + 1) g))) := by
  intro n g
  apply ext.incl_inj n
  rw [ext_incl_hom_add ext n, ext_incl_hom_neg ext n,
      ext_incl_hom_add ext n, ext_incl_hom_neg ext n,
      ← ext.incl_face n 0 (Nat.zero_le (n + 1))]
  rw [htau' n g, htau n g, hu n (G.sset.face n 0 g), hu (n + 1) g]
  have hE0 := E.face_hom n 0 (Nat.zero_le (n + 1))
  rw [hE0.2, grp_hom_inv _ _ _ hE0]
  rw [grp_inv_mul_rev (E.grp n), grp_inv_inv (E.grp n),
      grp_inv_mul_rev (E.grp n), grp_inv_inv (E.grp n)]
  have hd0_sp : E.sset.face n 0 (pcs'.sec (n + 1) g) =
      (E.grp n).mul (ext.incl n (A.sset.face n 0 (u (n + 1) g))) (E.sset.face n 0 (pcs.sec (n + 1) g)) := by
    rw [← ext.incl_face n 0 (Nat.zero_le (n + 1)), hu (n + 1) g, hE0.2, grp_hom_inv _ _ _ hE0,
        (E.grp n).mul_assoc, (E.grp n).inv_mul, (E.grp n).mul_one]
  rw [hd0_sp, grp_inv_mul_rev (E.grp n)]
  have hcent_du : ∀ e : E.Obj n,
      (E.grp n).mul ((E.grp n).inv (ext.incl n (A.sset.face n 0 (u (n + 1) g)))) e =
        (E.grp n).mul e ((E.grp n).inv (ext.incl n (A.sset.face n 0 (u (n + 1) g)))) := by
    intro e
    rw [← ext_incl_hom_neg ext n]
    exact ext.incl_central n ((A.ab n).neg (A.sset.face n 0 (u (n + 1) g))) e
  rw [← (E.grp n).mul_assoc (pcs'.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))
        ((E.grp n).inv (ext.incl n (A.sset.face n 0 (u (n + 1) g)))),
      (E.grp n).mul_assoc
        ((E.grp n).mul (pcs'.sec n (G.sset.face n 0 g)) ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
        ((E.grp n).inv (ext.incl n (A.sset.face n 0 (u (n + 1) g))))
        ((E.grp n).mul (E.sset.face n 0 (pcs.sec (n + 1) g)) ((E.grp n).inv (pcs.sec n (G.sset.face n 0 g)))),
      hcent_du ((E.grp n).mul (E.sset.face n 0 (pcs.sec (n + 1) g)) ((E.grp n).inv (pcs.sec n (G.sset.face n 0 g)))),
      ← (E.grp n).mul_assoc
        ((E.grp n).mul (pcs'.sec n (G.sset.face n 0 g)) ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
        ((E.grp n).mul (E.sset.face n 0 (pcs.sec (n + 1) g)) ((E.grp n).inv (pcs.sec n (G.sset.face n 0 g))))
        ((E.grp n).inv (ext.incl n (A.sset.face n 0 (u (n + 1) g)))),
      (E.grp n).mul_assoc (pcs'.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))
        ((E.grp n).mul (E.sset.face n 0 (pcs.sec (n + 1) g)) ((E.grp n).inv (pcs.sec n (G.sset.face n 0 g)))),
      grp_inv_mul_cancel_left (E.grp n)]
  rw [← (E.grp n).mul_assoc (E.sset.face n 0 (pcs.sec (n + 1) g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))
        ((E.grp n).inv (ext.incl n (A.sset.face n 0 (u (n + 1) g)))),
      (E.grp n).mul_inv, (E.grp n).one_mul]

/-! ### Section 4: Part 4 — Discrete Nerve `Wbar Pi`, `K(A, 2)`, and Classifying Map `w_c` -/

private theorem nerveFace_face {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n i j : Nat) (t : NerveTuple Pi (n + 2)),
      i ≤ j → j ≤ n + 1 →
      nerveFace gPi n i (nerveFace gPi (n + 1) (j + 1) t) =
        nerveFace gPi n j (nerveFace gPi (n + 1) i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t _ _
    cases t; rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, b, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => simp only [nerveFace]
      | succ j' => simp only [nerveFace]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero =>
            rcases rest with ⟨c, rest'⟩
            simp only [nerveFace]
            rw [gPi.mul_assoc]
          | succ j'' =>
            simp only [nerveFace]; rfl
        | succ i'' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [nerveFace]
            have hrec := ih (i'' + 1) (j'' + 1) (b, rest) (by omega) (by omega)
            simp only [nerveFace] at hrec
            rw [hrec]

private theorem nerveDeg_deg {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n i j : Nat) (t : NerveTuple Pi n),
      i ≤ j → j ≤ n →
      nerveDeg gPi (n + 1) (j + 1) (nerveDeg gPi n i t) =
        nerveDeg gPi (n + 1) i (nerveDeg gPi n j t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    cases t
    rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [nerveDeg]
        rw [ih i' j' rest (by omega) (by omega)]

private theorem nerveFace_deg_lt {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n i j : Nat) (t : NerveTuple Pi (n + 1)),
      i < j → j ≤ n + 1 →
      nerveFace gPi (n + 1) i (nerveDeg gPi (n + 1) j t) =
        nerveDeg gPi n (j - 1) (nerveFace gPi n i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    rcases t with ⟨a, rest⟩
    cases rest
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1
    rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, b, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ j'' => simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]; rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero => omega
          | succ j'' => simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]; rfl
        | succ i'' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]
            have hrec := ih (i'' + 1) (j'' + 1) (b, rest) (by omega) (by omega)
            simp only [nerveDeg, Nat.add_sub_cancel] at hrec
            rw [hrec]

private theorem nerveFace_deg_eq {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n j : Nat) (t : NerveTuple Pi n),
      j ≤ n →
      nerveFace gPi n j (nerveDeg gPi n j t) = t := by
  intro n
  induction n with
  | zero =>
    intro j t hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases t
    rfl
  | succ n ih =>
    intro j t hj
    rcases t with ⟨a, rest⟩
    cases j with
    | zero => rfl
    | succ j' =>
      cases j' with
      | zero =>
        simp only [nerveDeg, nerveFace]
        cases n with
        | zero => cases rest; simp only [gPi.mul_one]; rfl
        | succ n' =>
          rcases rest with ⟨b, rest'⟩
          simp only [gPi.mul_one]; rfl
      | succ j'' =>
        simp only [nerveDeg, nerveFace]
        rw [ih (j'' + 1) rest (by omega)]

private theorem nerveFace_deg_succ {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n j : Nat) (t : NerveTuple Pi n),
      j ≤ n →
      nerveFace gPi n (j + 1) (nerveDeg gPi n j t) = t := by
  intro n
  induction n with
  | zero =>
    intro j t hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases t
    rfl
  | succ n ih =>
    intro j t hj
    rcases t with ⟨a, rest⟩
    cases j with
    | zero =>
      simp only [nerveDeg, nerveFace, gPi.one_mul]
      rfl
    | succ j' =>
      simp only [nerveDeg, nerveFace]
      rw [ih j' rest (by omega)]

private theorem nerveFace_deg_gt {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n i j : Nat) (t : NerveTuple Pi (n + 1)),
      j + 1 < i → i ≤ n + 2 →
      nerveFace gPi (n + 1) i (nerveDeg gPi (n + 1) j t) =
        nerveDeg gPi n j (nerveFace gPi n (i - 1) t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hji hi
    rcases t with ⟨a, rest⟩
    cases rest
    have hj0 : j = 0 := by omega
    have hi2 : i = 2 := by omega
    subst hj0; subst hi2
    rfl
  | succ n ih =>
    intro i j t hji hi
    rcases t with ⟨a, b, rest⟩
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' => simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]; rfl
    | succ j' =>
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' =>
          cases i'' with
          | zero => omega
          | succ i''' =>
            simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]
            have hrec := ih (i''' + 2) j' (b, rest) (by omega) (by omega)
            have hsub : i''' + 2 - 1 = i''' + 1 := rfl
            rw [hsub] at hrec
            exact congrArg (fun x => (a, x)) hrec

private def mkNerveSimplicialSet {Pi : Type} (gPi : GroupData Pi) :
    SimplicialSetOn (NerveTuple Pi) where
  face := nerveFace gPi
  deg := nerveDeg gPi
  face_face := nerveFace_face gPi
  deg_deg := nerveDeg_deg gPi
  face_deg_lt := nerveFace_deg_lt gPi
  face_deg_eq := nerveFace_deg_eq gPi
  face_deg_succ := nerveFace_deg_succ gPi
  face_deg_gt := nerveFace_deg_gt gPi

private theorem deltaFaceMap_mono (m a b : Nat) (h : a ≤ b) :
    deltaFaceMap m a ≤ deltaFaceMap m b := by
  simp only [deltaFaceMap]
  split <;> split <;> omega

private theorem deltaFaceMap_le (m a n : Nat) (h : a ≤ n) :
    deltaFaceMap m a ≤ n + 1 := by
  simp only [deltaFaceMap]
  split <;> omega

private theorem deltaDegMap_mono (m a b : Nat) (h : a ≤ b) :
    deltaDegMap m a ≤ deltaDegMap m b := by
  simp only [deltaDegMap]
  split <;> split <;> omega

private theorem deltaDegMap_le (m a n : Nat) (hm : m ≤ n) (h : a ≤ n + 1) :
    deltaDegMap m a ≤ n := by
  simp only [deltaDegMap]
  split <;> omega

private theorem deltaFaceMap_comp (i j v : Nat) (hij : i ≤ j) :
    deltaFaceMap (j + 1) (deltaFaceMap i v) = deltaFaceMap i (deltaFaceMap j v) := by
  simp only [deltaFaceMap]
  by_cases h1 : v < i <;> by_cases h2 : v < j <;> simp [h1, h2] <;>
    (try split) <;> (try split) <;> omega

private theorem deltaDegMap_comp (i j v : Nat) (hij : i ≤ j) :
    deltaDegMap i (deltaDegMap (j + 1) v) = deltaDegMap j (deltaDegMap i v) := by
  simp only [deltaDegMap]
  by_cases h1 : v ≤ i <;> by_cases h2 : v ≤ j + 1 <;> simp [h1, h2] <;> (try split) <;> omega

private theorem deltaDegMap_face_lt (i j v : Nat) (hij : i < j) :
    deltaDegMap j (deltaFaceMap i v) = deltaFaceMap i (deltaDegMap (j - 1) v) := by
  simp only [deltaDegMap, deltaFaceMap]
  by_cases h1 : v < i <;> by_cases h2 : v ≤ j - 1 <;> simp [h1, h2] <;>
    (try split) <;> (try split) <;> omega

private theorem deltaDegMap_face_eq (j v : Nat) :
    deltaDegMap j (deltaFaceMap j v) = v := by
  simp only [deltaDegMap, deltaFaceMap]
  by_cases h1 : v < j <;> simp [h1] <;> omega

private theorem deltaDegMap_face_succ (j v : Nat) :
    deltaDegMap j (deltaFaceMap (j + 1) v) = v := by
  simp only [deltaDegMap, deltaFaceMap]
  by_cases h1 : v < j + 1 <;> simp [h1] <;> omega

private theorem deltaDegMap_face_gt (i j v : Nat) (hji : j + 1 < i) :
    deltaDegMap j (deltaFaceMap i v) = deltaFaceMap (i - 1) (deltaDegMap j v) := by
  simp only [deltaDegMap, deltaFaceMap]
  by_cases h1 : v < i <;> by_cases h2 : v ≤ j <;> simp [h1, h2] <;>
    (try split) <;> (try split) <;> omega

private def ka2Face {A : Type} (gA : AbGroupData A) (n m : Nat) (spx : KA2Simplex A gA (n + 1)) :
    KA2Simplex A gA n where
  val i j k := spx.val (deltaFaceMap m i) (deltaFaceMap m j) (deltaFaceMap m k)
  norm_left _ _ := spx.norm_left _ _
  norm_right _ _ := spx.norm_right _ _
  cocycle i j k l hij hjk hkl hl :=
    spx.cocycle (deltaFaceMap m i) (deltaFaceMap m j) (deltaFaceMap m k) (deltaFaceMap m l)
      (deltaFaceMap_mono m i j hij)
      (deltaFaceMap_mono m j k hjk)
      (deltaFaceMap_mono m k l hkl)
      (deltaFaceMap_le m l n hl)

private def ka2Deg {A : Type} (gA : AbGroupData A) (n m : Nat) (spx : KA2Simplex A gA n) :
    KA2Simplex A gA (n + 1) where
  val i j k := spx.val (deltaDegMap (min m n) i) (deltaDegMap (min m n) j) (deltaDegMap (min m n) k)
  norm_left _ _ := spx.norm_left _ _
  norm_right _ _ := spx.norm_right _ _
  cocycle i j k l hij hjk hkl hl :=
    spx.cocycle (deltaDegMap (min m n) i) (deltaDegMap (min m n) j)
      (deltaDegMap (min m n) k) (deltaDegMap (min m n) l)
      (deltaDegMap_mono (min m n) i j hij)
      (deltaDegMap_mono (min m n) j k hjk)
      (deltaDegMap_mono (min m n) k l hkl)
      (deltaDegMap_le (min m n) l n (Nat.min_le_right m n) hl)

private theorem ka2Simplex_ext {A : Type} {gA : AbGroupData A} {n : Nat}
    {x y : KA2Simplex A gA n} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private def mkKA2SimplicialSet {A : Type} (gA : AbGroupData A) :
    SimplicialSetOn (KA2Simplex A gA) where
  face := ka2Face gA
  deg := ka2Deg gA
  face_face _ i j _ hij _ := by
    apply ka2Simplex_ext
    funext _ _ _
    simp only [ka2Face, deltaFaceMap_comp i j _ hij]
  deg_deg n i j _ hij hj := by
    apply ka2Simplex_ext
    funext _ _ _
    have hi_le : i ≤ n := Nat.le_trans hij hj
    simp only [ka2Deg, Nat.min_eq_left hi_le, Nat.min_eq_left hj,
                 Nat.min_eq_left (Nat.succ_le_succ hj), Nat.min_eq_left (Nat.le_succ_of_le hi_le),
                 deltaDegMap_comp i j _ hij]
  face_deg_lt n i j _ hij hj := by
    apply ka2Simplex_ext
    funext _ _ _
    have hjm : j - 1 ≤ n := by omega
    simp only [ka2Face, ka2Deg, Nat.min_eq_left hj, Nat.min_eq_left hjm,
                 deltaDegMap_face_lt i j _ hij]
  face_deg_eq n j _ hj := by
    apply ka2Simplex_ext
    funext _ _ _
    simp only [ka2Face, ka2Deg, Nat.min_eq_left hj, deltaDegMap_face_eq j]
  face_deg_succ n j _ hj := by
    apply ka2Simplex_ext
    funext _ _ _
    simp only [ka2Face, ka2Deg, Nat.min_eq_left hj, deltaDegMap_face_succ j]
  face_deg_gt n i j _ hji hi := by
    apply ka2Simplex_ext
    funext _ _ _
    have hj_le1 : j ≤ n + 1 := by omega
    have hj_le : j ≤ n := by omega
    simp only [ka2Face, ka2Deg, Nat.min_eq_left hj_le1, Nat.min_eq_left hj_le,
                 deltaDegMap_face_gt i j _ hji]

private theorem nerveSegment_self {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n : Nat) (t : NerveTuple Pi n) (i : Nat),
      nerveSegment gPi n t i i = gPi.one := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro t i
    rcases t with ⟨g, rest⟩
    cases i with
    | zero => rfl
    | succ i' => exact ih rest i'

private theorem nerveSegment_mul {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n : Nat) (t : NerveTuple Pi n) (i j k : Nat),
      i ≤ j → j ≤ k →
      gPi.mul (nerveSegment gPi n t i j) (nerveSegment gPi n t j k) =
        nerveSegment gPi n t i k := by
  intro n
  induction n with
  | zero =>
    intro t i j k _ _
    exact gPi.one_mul gPi.one
  | succ n ih =>
    intro t i j k hij hjk
    rcases t with ⟨g, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [nerveSegment]
        exact gPi.one_mul _
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [nerveSegment, beq_self_eq_true, ↓reduceIte]
          have hne_j : (j' + 1 == 0) = false := rfl
          have hne_k : (k' + 1 == 0) = false := rfl
          simp only [hne_j, hne_k, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          rw [gPi.mul_assoc, ih rest 0 j' k' (Nat.zero_le _) (by omega)]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [nerveSegment]
          exact ih rest i' j' k' (by omega) (by omega)

private theorem nerveSegment_face {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n m : Nat) (t : NerveTuple Pi (n + 1)) (i j : Nat),
      m ≤ n + 1 → i ≤ j → j ≤ n →
      nerveSegment gPi n (nerveFace gPi n m t) i j =
        nerveSegment gPi (n + 1) t (deltaFaceMap m i) (deltaFaceMap m j) := by
  intro n
  induction n with
  | zero =>
    intro m t i j hm hij hjn
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rcases t with ⟨g, rest⟩
    cases rest
    cases m with
    | zero => rfl
    | succ m' =>
      cases m' with
      | zero => rfl
      | succ _ => omega
  | succ n ih =>
    intro m t i j hm hij hjn
    rcases t with ⟨g, b, rest⟩
    cases m with
    | zero =>
      simp only [nerveFace, deltaFaceMap]
      have hne_i : ¬ i < 0 := by omega
      have hne_j : ¬ j < 0 := by omega
      simp only [hne_i, hne_j, ↓reduceIte, nerveSegment]
      rfl
    | succ m' =>
      cases m' with
      | zero =>
        simp only [nerveFace, deltaFaceMap]
        cases i with
        | zero =>
          cases j with
          | zero => simp [nerveSegment]
          | succ j' =>
            have h0 : (0 < 1) := by omega
            have hj : ¬ j' + 1 < 1 := by omega
            simp only [h0, hj, ↓reduceIte, nerveSegment, Nat.add_sub_cancel]
            split <;> simp_all [gPi.mul_assoc]
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            have hi : ¬ i' + 1 < 1 := by omega
            have hj : ¬ j' + 1 < 1 := by omega
            simp only [hi, hj, ↓reduceIte, nerveSegment, Nat.add_sub_cancel]
            rfl
      | succ m'' =>
        simp only [nerveFace]
        cases i with
        | zero =>
          cases j with
          | zero =>
            simp only [deltaFaceMap]
            by_cases h0 : (0 : Nat) < m'' + 2 <;> simp [h0, nerveSegment]
          | succ j' =>
            have hrec := ih (m'' + 1) (b, rest) 0 j' (by omega) (Nat.zero_le _) (by omega)
            have h0 : (0 : Nat) < m'' + 2 := by omega
            have h0' : (0 : Nat) < m'' + 1 := by omega
            simp only [deltaFaceMap, h0, h0', ↓reduceIte] at hrec ⊢
            have hne_dj : (deltaFaceMap (m'' + 2) (j' + 1) == 0) = false := by
              simp only [deltaFaceMap]; split <;> rfl
            have hd_sub : deltaFaceMap (m'' + 2) (j' + 1) - 1 = deltaFaceMap (m'' + 1) j' := by
              simp only [deltaFaceMap]; split <;> split <;> omega
            change gPi.mul g (nerveSegment gPi n (nerveFace gPi n (m'' + 1) (b, rest)) 0 j') =
              if (deltaFaceMap (m'' + 2) (j' + 1) == 0) = true then gPi.one
              else gPi.mul g (nerveSegment gPi (n + 1) (b, rest) 0 (deltaFaceMap (m'' + 2) (j' + 1) - 1))
            rw [hne_dj, hd_sub, hrec]
            rfl
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            have hrec := ih (m'' + 1) (b, rest) i' j' (by omega) (by omega) (by omega)
            have hdi : deltaFaceMap (m'' + 2) (i' + 1) = deltaFaceMap (m'' + 1) i' + 1 := by
              simp only [deltaFaceMap]; split <;> split <;> omega
            have hdj : deltaFaceMap (m'' + 2) (j' + 1) = deltaFaceMap (m'' + 1) j' + 1 := by
              simp only [deltaFaceMap]; split <;> split <;> omega
            rw [hdi, hdj]
            simp only [nerveSegment]
            exact hrec

private theorem nerveSegment_deg {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n m : Nat) (t : NerveTuple Pi n) (i j : Nat),
      m ≤ n → i ≤ j →
      nerveSegment gPi (n + 1) (nerveDeg gPi n m t) i j =
        nerveSegment gPi n t (deltaDegMap m i) (deltaDegMap m j) := by
  intro n
  induction n with
  | zero =>
    intro m t i j hm hij
    cases t
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [nerveDeg, deltaDegMap]
    cases i with
    | zero =>
      cases j with
      | zero => simp [nerveSegment]
      | succ j' => simp [nerveSegment, gPi.one_mul]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => simp [nerveSegment]
  | succ n ih =>
    intro m t i j hm hij
    rcases t with ⟨g, rest⟩
    cases m with
    | zero =>
      simp only [nerveDeg, deltaDegMap]
      cases i with
      | zero =>
        cases j with
        | zero => simp [nerveSegment]
        | succ j' =>
          simp only [nerveSegment, beq_self_eq_true, ↓reduceIte, gPi.one_mul]
          rfl
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [nerveSegment]
          rfl
    | succ m' =>
      simp only [nerveDeg]
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [deltaDegMap]
          have h0 : (0 : Nat) ≤ m' + 1 := by omega
          simp [h0, nerveSegment]
        | succ j' =>
          have hrec := ih m' rest 0 j' (by omega) (Nat.zero_le _)
          have h0 : (0 : Nat) ≤ m' + 1 := by omega
          have h0' : (0 : Nat) ≤ m' := by omega
          simp only [deltaDegMap, h0, h0', ↓reduceIte] at hrec ⊢
          have hne_dj : (deltaDegMap (m' + 1) (j' + 1) == 0) = false := by
            cases hval : deltaDegMap (m' + 1) (j' + 1) with
            | zero => simp only [deltaDegMap] at hval; split at hval <;> omega
            | succ _ => rfl
          have hd_sub : deltaDegMap (m' + 1) (j' + 1) - 1 = deltaDegMap m' j' := by
            simp only [deltaDegMap]; split <;> split <;> omega
          change gPi.mul g (nerveSegment gPi (n + 1) (nerveDeg gPi n m' rest) 0 j') =
            if (deltaDegMap (m' + 1) (j' + 1) == 0) = true then gPi.one
            else gPi.mul g (nerveSegment gPi n rest 0 (deltaDegMap (m' + 1) (j' + 1) - 1))
          rw [hne_dj, hd_sub, hrec]
          rfl
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hrec := ih m' rest i' j' (by omega) (by omega)
          have hdi : deltaDegMap (m' + 1) (i' + 1) = deltaDegMap m' i' + 1 := by
            simp only [deltaDegMap]; split <;> split <;> omega
          have hdj : deltaDegMap (m' + 1) (j' + 1) = deltaDegMap m' j' + 1 := by
            simp only [deltaDegMap]; split <;> split <;> omega
          rw [hdi, hdj]
          simp only [nerveSegment]
          exact hrec

private def cocycleToKA2Simplex {Pi A : Type} (gPi : GroupData Pi) (gA : AbGroupData A)
    (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c)
    (n : Nat) (t : NerveTuple Pi n) : KA2Simplex A gA n where
  val i j k := if k ≤ n then cocycleToKA2Val gPi c n t i j k else gA.zero
  norm_left i j := by
    by_cases hj : j ≤ n
    · simp only [hj, ↓reduceIte, cocycleToKA2Val, nerveSegment_self]
      exact (hc.1 _).1
    · simp only [hj, ↓reduceIte]
  norm_right i k := by
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceIte, cocycleToKA2Val, nerveSegment_self]
      exact (hc.1 _).2
    · simp only [hk, ↓reduceIte]
  cocycle i j k l hij hjk hkl hl := by
    have hik : k ≤ n := Nat.le_trans hkl hl
    simp only [hl, hik, ↓reduceIte, cocycleToKA2Val]
    have h1 := hc.2 (nerveSegment gPi n t i j) (nerveSegment gPi n t j k) (nerveSegment gPi n t k l)
    rw [nerveSegment_mul gPi n t i j k hij hjk,
        nerveSegment_mul gPi n t j k l hjk hkl] at h1
    rw [gA.add_comm (c (nerveSegment gPi n t i k) (nerveSegment gPi n t k l))]
    exact h1.symm

private theorem nerveSegment_gt {Pi : Type} (gPi : GroupData Pi) :
    ∀ (n : Nat) (t : NerveTuple Pi n) (a b : Nat),
      b < a → nerveSegment gPi n t a b = gPi.one := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ihn =>
    intro t a b hba
    rcases t with ⟨g, rest⟩
    cases a with
    | zero => omega
    | succ a' =>
      cases b with
      | zero =>
        simp only [nerveSegment]
        cases a' with
        | zero => exact nerveSegment_self gPi n rest 0
        | succ a'' => exact ihn rest (a'' + 1) 0 (Nat.zero_lt_succ a'')
      | succ b' =>
        simp only [nerveSegment]
        exact ihn rest a' b' (by omega)

private def cocycleToClassifyingMap {Pi A : Type} (gPi : GroupData Pi) (gA : AbGroupData A)
    (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c) :
    SimplicialMap (mkNerveSimplicialSet gPi) (mkKA2SimplicialSet gA) where
  app n t := cocycleToKA2Simplex gPi gA c hc n t
  comm_face n m t hm := by
    apply ka2Simplex_ext
    funext i j k
    simp only [mkNerveSimplicialSet, mkKA2SimplicialSet, ka2Face, cocycleToKA2Simplex]
    by_cases hk : k ≤ n
    · have hdk : deltaFaceMap m k ≤ n + 1 := deltaFaceMap_le m k n hk
      simp only [hk, hdk, ↓reduceIte, cocycleToKA2Val]
      by_cases hij : i ≤ j
      · by_cases hjk : j ≤ k
        · rw [nerveSegment_face gPi n m t i j hm hij (Nat.le_trans hjk hk),
              nerveSegment_face gPi n m t j k hm hjk hk]
        · have hkj : k < j := by omega
          have hdkj : deltaFaceMap m k < deltaFaceMap m j := by
            simp only [deltaFaceMap]; split <;> split <;> omega
          rw [nerveSegment_gt gPi n _ j k hkj,
              nerveSegment_gt gPi (n + 1) _ (deltaFaceMap m j) (deltaFaceMap m k) hdkj,
              (hc.1 _).2, (hc.1 _).2]
      · have hji : j < i := by omega
        have hdji : deltaFaceMap m j < deltaFaceMap m i := by
          simp only [deltaFaceMap]; split <;> split <;> omega
        rw [nerveSegment_gt gPi n _ i j hji,
            nerveSegment_gt gPi (n + 1) _ (deltaFaceMap m i) (deltaFaceMap m j) hdji,
            (hc.1 _).1, (hc.1 _).1]
    · have hdk : ¬ deltaFaceMap m k ≤ n + 1 := by
        simp only [deltaFaceMap]; split <;> omega
      simp only [hk, hdk, ↓reduceIte]
  comm_deg n m t hm := by
    apply ka2Simplex_ext
    funext i j k
    have hm_min : min m n = m := Nat.min_eq_left hm
    simp only [mkNerveSimplicialSet, mkKA2SimplicialSet, ka2Deg, cocycleToKA2Simplex, hm_min]
    by_cases hk : k ≤ n + 1
    · have hdk : deltaDegMap m k ≤ n := deltaDegMap_le m k n hm hk
      simp only [hk, hdk, ↓reduceIte, cocycleToKA2Val]
      have hseg_deg : ∀ a b : Nat,
          nerveSegment gPi (n + 1) (nerveDeg gPi n m t) a b =
            nerveSegment gPi n t (deltaDegMap m a) (deltaDegMap m b) := by
        intro a b
        by_cases hab : a ≤ b
        · exact nerveSegment_deg gPi n m t a b hm hab
        · have hba : b < a := by omega
          have hdba : deltaDegMap m b ≤ deltaDegMap m a := deltaDegMap_mono m b a (by omega)
          rw [nerveSegment_gt gPi (n + 1) _ a b hba]
          by_cases heq : deltaDegMap m a = deltaDegMap m b
          · rw [heq, nerveSegment_self]
          · rw [nerveSegment_gt gPi n _ _ _ (by omega)]
      rw [hseg_deg i j, hseg_deg j k]
    · have hdk : ¬ deltaDegMap m k ≤ n := by
        simp only [deltaDegMap]; split <;> omega
      simp only [hk, hdk, ↓reduceIte]

private theorem isNorm2Cocycle_add_coboundary {Pi A : Type} (gPi : GroupData Pi) (gA : AbGroupData A)
    (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c) (b : Pi → A) (hb : b gPi.one = gA.zero) :
    IsNorm2Cocycle gPi gA (fun x y => gA.add (c x y) (groupCoboundary2 gPi gA b x y)) := by
  refine ⟨?_, ?_⟩
  · intro x
    constructor
    · simp only [groupCoboundary2, (hc.1 x).1, hb, gPi.one_mul, gA.zero_add, gA.add_neg]
    · simp only [groupCoboundary2, (hc.1 x).2, hb, gPi.mul_one, gA.add_neg, gA.add_zero, gA.zero_add]
  · intro x y z
    have hcoc := hc.2 x y z
    simp only [groupCoboundary2, gPi.mul_assoc]
    have hcancel1 : ∀ (c1 c2 u v w t : A),
        gA.add (gA.add c1 (gA.add u (gA.add v (gA.neg w))))
          (gA.add c2 (gA.add w t)) =
        gA.add (gA.add c1 c2) (gA.add u (gA.add v t)) := by
      intro c1 c2 u v w t
      have ha : gA.add (gA.add u (gA.add v (gA.neg w))) (gA.add w t) =
          gA.add u (gA.add v t) := by
        rw [gA.add_assoc u, gA.add_assoc v, ← gA.add_assoc (gA.neg w) w t,
            gA.neg_add, gA.zero_add]
      have hb : ∀ (p q r s : A),
          gA.add (gA.add p q) (gA.add r s) = gA.add (gA.add p r) (gA.add q s) := by
        intro p q r s
        rw [gA.add_assoc p q (gA.add r s), gA.add_comm q (gA.add r s),
            gA.add_assoc r s q, gA.add_comm s q, ← gA.add_assoc p r (gA.add q s)]
      rw [hb, ha]
    have h1 := hcancel1 (c x y) (c (gPi.mul x y) z) (b x) (b y) (b (gPi.mul x y))
      (gA.add (b z) (gA.neg (b (gPi.mul x (gPi.mul y z)))))
    have h2 : gA.add
        (gA.add (c y z) (gA.add (b y) (gA.add (b z) (gA.neg (b (gPi.mul y z))))))
        (gA.add (c x (gPi.mul y z)) (gA.add (b x) (gA.add (b (gPi.mul y z)) (gA.neg (b (gPi.mul x (gPi.mul y z))))))) =
        gA.add (gA.add (c y z) (c x (gPi.mul y z)))
          (gA.add (b x) (gA.add (b y) (gA.add (b z) (gA.neg (b (gPi.mul x (gPi.mul y z))))))) := by
      rw [gA.add_comm (b x) (gA.add (b (gPi.mul y z)) _),
          gA.add_assoc (b (gPi.mul y z)) (gA.neg (b (gPi.mul x (gPi.mul y z)))) (b x)]
      have h2a := hcancel1 (c y z) (c x (gPi.mul y z)) (b y) (b z) (b (gPi.mul y z))
        (gA.add (gA.neg (b (gPi.mul x (gPi.mul y z)))) (b x))
      rw [h2a]
      congr 1
      rw [gA.add_comm (gA.neg (b (gPi.mul x (gPi.mul y z)))) (b x),
          gA.add_comm (b y) (gA.add (b z) _),
          ← gA.add_assoc (b z) (b x), gA.add_comm (b z) (b x),
          gA.add_assoc (b x) (b z),
          gA.add_assoc (b x), gA.add_comm (gA.add (b z) _) (b y)]
    rw [h1, h2, hcoc]

/-! ### Section 5: Main Proof -/

private theorem main_proved :
    (∀ (A : SimplicialAbGroup),
      ∃ (WbarA : SimplicialSetOn (WbarTuple A)),
        (∀ n i, i ≤ n + 1 → ∀ t : WbarTuple A (n + 1),
          WbarA.face n i t = wbarFace A n i t) ∧
        (∀ n j, j ≤ n → ∀ t : WbarTuple A n,
          WbarA.deg n j t = wbarDeg A n j t)) ∧
    (∀ (A : SimplicialAbGroup) (E G : SimplicialGroup)
        (ext : SimplicialCentralExt A E G) (pcs : PseudoCrossSection ext)
        (WbarA : SimplicialSetOn (WbarTuple A))
        (_hWbar : (∀ n i, i ≤ n + 1 → ∀ t : WbarTuple A (n + 1),
            WbarA.face n i t = wbarFace A n i t) ∧
          (∀ n j, j ≤ n → ∀ t : WbarTuple A n,
            WbarA.deg n j t = wbarDeg A n j t)),
      ∃ (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
        (w : SimplicialMap G.sset WbarA),
        IsTwistingFunction A G tau ∧
        (∀ n (g : G.Obj (n + 1)),
          ext.incl n (tau n g) =
            (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
              ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))) ∧
        (∀ n (g : G.Obj n),
          w.app n g = twistingToWbar A G tau n g)) ∧
    (∀ (A : SimplicialAbGroup) (E G : SimplicialGroup)
        (ext : SimplicialCentralExt A E G) (pcs pcs' : PseudoCrossSection ext)
        (tau tau' : (n : Nat) → G.Obj (n + 1) → A.Obj n)
        (_htau : ∀ n g, ext.incl n (tau n g) =
          (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
            ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
        (_htau' : ∀ n g, ext.incl n (tau' n g) =
          (E.grp n).mul (pcs'.sec n (G.sset.face n 0 g))
            ((E.grp n).inv (E.sset.face n 0 (pcs'.sec (n + 1) g)))),
      ∃ (c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n)
        (u : (n : Nat) → G.Obj n → A.Obj n),
        (∀ n, IsNorm2Cocycle (G.grp n) (A.ab n) (c n)) ∧
        (∀ n g h,
          A.sset.face n 0 (c (n + 1) g h) =
            (A.ab n).add (c n (G.sset.face n 0 g) (G.sset.face n 0 h))
              ((A.ab n).add (tau n ((G.grp (n + 1)).mul g h))
                ((A.ab n).add ((A.ab n).neg (tau n g)) ((A.ab n).neg (tau n h))))) ∧
        (∀ n g,
          ext.incl n (u n g) =
            (E.grp n).mul (pcs'.sec n g) ((E.grp n).inv (pcs.sec n g))) ∧
        (∀ n (g : G.Obj (n + 1)),
          (A.ab n).add (tau' n g) ((A.ab n).neg (tau n g)) =
            (A.ab n).add (u n (G.sset.face n 0 g))
              ((A.ab n).neg (A.sset.face n 0 (u (n + 1) g))))) ∧
    (∀ (Pi A : Type) (gPi : GroupData Pi) (gA : AbGroupData A)
        (c : Pi → Pi → A) (_hc : IsNorm2Cocycle gPi gA c),
      ∃ (BPi : SimplicialSetOn (NerveTuple Pi))
        (KA2 : SimplicialSetOn (KA2Simplex A gA))
        (wc : SimplicialMap BPi KA2),
        (∀ n i, i ≤ n + 1 → ∀ t : NerveTuple Pi (n + 1),
          BPi.face n i t = nerveFace gPi n i t) ∧
        (∀ n j, j ≤ n → ∀ t : NerveTuple Pi n,
          BPi.deg n j t = nerveDeg gPi n j t) ∧
        (∀ n m (spx : KA2Simplex A gA (n + 1)) (i j k : Nat),
          m ≤ n + 1 → i < j → j < k → k ≤ n →
          (KA2.face n m spx).val i j k =
            spx.val (deltaFaceMap m i) (deltaFaceMap m j) (deltaFaceMap m k)) ∧
        (∀ n m (spx : KA2Simplex A gA n) (i j k : Nat),
          m ≤ n → i < j → j < k → k ≤ n + 1 →
          (KA2.deg n m spx).val i j k =
            spx.val (deltaDegMap m i) (deltaDegMap m j) (deltaDegMap m k)) ∧
        (∀ n (t : NerveTuple Pi n) (i j k : Nat), i < j → j < k → k ≤ n →
          (wc.app n t).val i j k = cocycleToKA2Val gPi c n t i j k) ∧
        (∀ (b : Pi → A), b gPi.one = gA.zero →
          ∃ wc' : SimplicialMap BPi KA2,
            ∀ n (t : NerveTuple Pi n) (i j k : Nat), i < j → j < k → k ≤ n →
              (wc'.app n t).val i j k =
                gA.add ((wc.app n t).val i j k)
                  (gA.add (cochain1OnNerve gPi b n t j k)
                    (gA.add (gA.neg (cochain1OnNerve gPi b n t i k))
                      (cochain1OnNerve gPi b n t i j))))) ∧
    ((∀ (F G A : Type) (gF : GroupData F) (gG : GroupData G) (gA : AbGroupData A)
        (pres : GroupPresentation F G gF gG) (s : G → F) (hs : ∀ g, pres.pi (s g) = g)
        (c : G → G → A) (b : G → A) (x y : F),
        gG.mul (pres.pi x) (pres.pi y) = gG.mul (pres.pi y) (pres.pi x) →
        commutatorCocycleEval gF gG gA pres
          (fun u v => gA.add (c u v) (groupCoboundary2 gG gA b u v)) s hs x y =
          commutatorCocycleEval gF gG gA pres c s hs x y) ∧
     (IsNorm2Cocycle z2Grp z2Ab z2Cocycle ∧
       ∀ b : Bool → Bool,
         (fun x y => xor (z2Cocycle x y) (groupCoboundary2 z2Grp z2Ab b x y)) ≠
           (fun _ _ => false))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    exact ⟨mkWbarSimplicialSet A, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro A E G ext pcs WbarA hWbar
    have htau_ex : ∀ (n : Nat) (g : G.Obj (n + 1)),
        ∃ a : A.Obj n, ext.incl n a =
          (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
            ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))) := by
      intro n g
      apply (ext.exact_ker n _).mp
      rw [(ext.proj_hom n).2, grp_hom_inv _ _ _ (ext.proj_hom n),
          pcs.sec_proj, ← ext.proj_face n 0 (Nat.zero_le (n + 1)),
          pcs.sec_proj, (G.grp n).mul_inv]
    let tau : (n : Nat) → G.Obj (n + 1) → A.Obj n :=
      fun n g => Classical.choose (htau_ex n g)
    have htau : ∀ n g, ext.incl n (tau n g) =
        (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
          ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))) :=
      fun n g => Classical.choose_spec (htau_ex n g)
    have htw := twisting_of_pcs ext pcs tau htau
    let w : SimplicialMap G.sset WbarA := {
      app := twistingToWbar A G tau
      comm_face := fun n i g hi => by
        rw [twistingToWbar_comm_face A G tau htw n i g hi, hWbar.1 n i hi]
      comm_deg := fun n j g hj => by
        have htau0 : ∀ g0 : G.Obj 0, tau 0 (G.sset.deg 0 0 g0) = (A.ab 0).zero := by
          intro g0
          apply ext.incl_inj 0
          rw [htau 0 (G.sset.deg 0 0 g0), ext_incl_hom_zero ext 0,
              ← pcs.sec_deg 0 0 (Nat.zero_le 0) g0,
              E.sset.face_deg_eq 0 0 (pcs.sec 0 g0) (Nat.zero_le 0),
              G.sset.face_deg_eq 0 0 g0 (Nat.zero_le 0), (E.grp 0).mul_inv]
        rw [twistingToWbar_comm_deg A G tau htw htau0 n j g hj, hWbar.2 n j hj]
    }
    exact ⟨tau, w, htw, htau, fun _ _ => rfl⟩
  · intro A E G ext pcs pcs' tau tau' htau htau'
    have hc_ex : ∀ (n : Nat) (g h : G.Obj n),
        ∃ a : A.Obj n, ext.incl n a =
          (E.grp n).mul ((E.grp n).mul (pcs.sec n g) (pcs.sec n h))
            ((E.grp n).inv (pcs.sec n ((G.grp n).mul g h))) := by
      intro n g h
      apply (ext.exact_ker n _).mp
      rw [(ext.proj_hom n).2, (ext.proj_hom n).2, grp_hom_inv _ _ _ (ext.proj_hom n),
          pcs.sec_proj, pcs.sec_proj, pcs.sec_proj, (G.grp n).mul_inv]
    let c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n :=
      fun n g h => Classical.choose (hc_ex n g h)
    have hc : ∀ n g h, ext.incl n (c n g h) =
        (E.grp n).mul ((E.grp n).mul (pcs.sec n g) (pcs.sec n h))
          ((E.grp n).inv (pcs.sec n ((G.grp n).mul g h))) :=
      fun n g h => Classical.choose_spec (hc_ex n g h)
    have hu_ex : ∀ (n : Nat) (g : G.Obj n),
        ∃ a : A.Obj n, ext.incl n a =
          (E.grp n).mul (pcs'.sec n g) ((E.grp n).inv (pcs.sec n g)) := by
      intro n g
      apply (ext.exact_ker n _).mp
      rw [(ext.proj_hom n).2, grp_hom_inv _ _ _ (ext.proj_hom n),
          pcs'.sec_proj, pcs.sec_proj, (G.grp n).mul_inv]
    let u : (n : Nat) → G.Obj n → A.Obj n :=
      fun n g => Classical.choose (hu_ex n g)
    have hu : ∀ n g, ext.incl n (u n g) =
        (E.grp n).mul (pcs'.sec n g) ((E.grp n).inv (pcs.sec n g)) :=
      fun n g => Classical.choose_spec (hu_ex n g)
    exact ⟨c, u, sec_cocycle_norm ext pcs c hc,
      sec_cocycle_boundary ext pcs tau htau c hc,
      hu,
      pcs_change_coboundary ext pcs pcs' tau tau' htau htau' u hu⟩
  · intro Pi A gPi gA c hc
    refine ⟨mkNerveSimplicialSet gPi, mkKA2SimplicialSet gA, cocycleToClassifyingMap gPi gA c hc,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ hm _ _ _ => by simp only [mkKA2SimplicialSet, ka2Deg, Nat.min_eq_left hm],
      fun _ _ _ _ _ _ _ hk => by simp only [cocycleToClassifyingMap, cocycleToKA2Simplex, hk, ↓reduceIte],
      ?_⟩
    intro b hb
    let c' : Pi → Pi → A := fun x y => gA.add (c x y) (groupCoboundary2 gPi gA b x y)
    have hc' := isNorm2Cocycle_add_coboundary gPi gA c hc b hb
    refine ⟨cocycleToClassifyingMap gPi gA c' hc', ?_⟩
    intro n t i j k hij hjk hk
    simp only [cocycleToClassifyingMap, cocycleToKA2Simplex, hk, ↓reduceIte, cocycleToKA2Val, c',
               groupCoboundary2, cochain1OnNerve]
    rw [nerveSegment_mul gPi n t i j k (by omega) (by omega)]
    congr 1
    rw [gA.add_comm (b (nerveSegment gPi n t i j))]
    rw [gA.add_assoc (b (nerveSegment gPi n t j k)) (gA.neg (b (nerveSegment gPi n t i k))) (b (nerveSegment gPi n t i j))]
  · refine ⟨?_, ?_⟩
    · intro F G A gF gG gA pres s hs c b x y hcomm
      simp only [commutatorCocycleEval, groupCoboundary2]
      rw [hcomm]
      have hd : gA.add
          (gA.add (c (pres.pi x) (pres.pi y))
            (gA.add (b (pres.pi x)) (gA.add (b (pres.pi y)) (gA.neg (b (gG.mul (pres.pi y) (pres.pi x)))))))
          (gA.neg (gA.add (c (pres.pi y) (pres.pi x))
            (gA.add (b (pres.pi y)) (gA.add (b (pres.pi x)) (gA.neg (b (gG.mul (pres.pi y) (pres.pi x)))))))) =
          gA.add (c (pres.pi x) (pres.pi y)) (gA.neg (c (pres.pi y) (pres.pi x))) := by
        have hswap : gA.add (b (pres.pi x)) (gA.add (b (pres.pi y)) (gA.neg (b (gG.mul (pres.pi y) (pres.pi x))))) =
            gA.add (b (pres.pi y)) (gA.add (b (pres.pi x)) (gA.neg (b (gG.mul (pres.pi y) (pres.pi x))))) := by
          rw [← gA.add_assoc, gA.add_comm (b (pres.pi x)) (b (pres.pi y)), gA.add_assoc]
        rw [hswap, ab_neg_add gA]
        have hpair : ∀ (p q d : A),
            gA.add (gA.add p d) (gA.add (gA.neg q) (gA.neg d)) = gA.add p (gA.neg q) := by
          intro p q d
          rw [gA.add_assoc p d, gA.add_comm (gA.neg q) (gA.neg d),
              ← gA.add_assoc d (gA.neg d), gA.add_neg, gA.zero_add]
        exact hpair _ _ _
      exact hd
    · constructor
      · refine ⟨?_, ?_⟩
        · intro x; cases x <;> decide
        · intro x y z; cases x <;> cases y <;> cases z <;> decide
      · intro b hzero
        have h00 := congrFun (congrFun hzero false) false
        have h11 := congrFun (congrFun hzero true) true
        simp only [z2Cocycle, groupCoboundary2, z2Grp, z2Ab] at h00 h11
        cases hbf : b false <;> cases hbt : b true <;> simp [hbf, hbt] at h00 h11

end OMA.P_mo_264588

theorem OMA.solution : type_of% @OMA.S_mo_264588.main :=
  OMA.P_mo_264588.main_proved
