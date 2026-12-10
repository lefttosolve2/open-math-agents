import OMAStatements.S_mo_243323

open OMA.S_mo_243323

namespace OMA.P_mo_243323

/-! ## Part 1: Canonical Lifting-Problem Equivalences under M6 -/

private theorem adjTensHom_symm_nat_X {V M : SmallCat} (E : EnrichedM6 V M)
    {X X' Y : M.Obj} {K : V.Obj} (f : M.Hom X X') (u : V.Hom K (E.homObj X' Y)) :
    M.comp ((E.adjTensHom X' Y K).symm u) (E.tensMapL f K) =
      (E.adjTensHom X Y K).symm (V.comp (E.homMapL f Y) u) := by
  apply (E.adjTensHom X Y K).injective
  rw [E.adjTensHom_nat_X, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem adjTensHom_symm_nat_Y {V M : SmallCat} (E : EnrichedM6 V M)
    {X Y Y' : M.Obj} {K : V.Obj} (g : M.Hom Y Y') (u : V.Hom K (E.homObj X Y)) :
    M.comp g ((E.adjTensHom X Y K).symm u) =
      (E.adjTensHom X Y' K).symm (V.comp (E.homMapR X g) u) := by
  apply (E.adjTensHom X Y' K).injective
  rw [E.adjTensHom_nat_Y, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem adjTensHom_symm_nat_K {V M : SmallCat} (E : EnrichedM6 V M)
    {X Y : M.Obj} {K K' : V.Obj} (h : V.Hom K K') (u : V.Hom K' (E.homObj X Y)) :
    M.comp ((E.adjTensHom X Y K').symm u) (E.tensMapR X h) =
      (E.adjTensHom X Y K).symm (V.comp u h) := by
  apply (E.adjTensHom X Y K).injective
  rw [E.adjTensHom_nat_K, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem adjTensCot_symm_nat_X {V M : SmallCat} (E : EnrichedM6 V M)
    {X X' Y : M.Obj} {K : V.Obj} (f : M.Hom X X') (u : M.Hom X' (E.cotObj Y K)) :
    M.comp ((E.adjTensCot X' Y K).symm u) (E.tensMapL f K) =
      (E.adjTensCot X Y K).symm (M.comp u f) := by
  apply (E.adjTensCot X Y K).injective
  rw [E.adjTensCot_nat_X, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem adjTensCot_symm_nat_Y {V M : SmallCat} (E : EnrichedM6 V M)
    {X Y Y' : M.Obj} {K : V.Obj} (g : M.Hom Y Y') (u : M.Hom X (E.cotObj Y K)) :
    M.comp g ((E.adjTensCot X Y K).symm u) =
      (E.adjTensCot X Y' K).symm (M.comp (E.cotMapL g K) u) := by
  apply (E.adjTensCot X Y' K).injective
  rw [E.adjTensCot_nat_Y, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem adjTensCot_symm_nat_K {V M : SmallCat} (E : EnrichedM6 V M)
    {X Y : M.Obj} {K K' : V.Obj} (h : V.Hom K K') (u : M.Hom X (E.cotObj Y K')) :
    M.comp ((E.adjTensCot X Y K').symm u) (E.tensMapR X h) =
      (E.adjTensCot X Y K).symm (M.comp (E.cotMapR Y h) u) := by
  apply (E.adjTensCot X Y K).injective
  rw [E.adjTensCot_nat_K, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem llp_pushoutProd_iff_pullbackHom {V M : SmallCat} (E : EnrichedM6 V M)
    {A B X Y : M.Obj} (i : M.Hom A B) {K L : V.Obj} (j : V.Hom K L) (p : M.Hom X Y)
    (po : PushoutSquare M (E.tensMapR A j) (E.tensMapL i K))
    (pbH : PullbackSquare V (E.homMapR A p) (E.homMapL i Y)) :
    HasLLP M (pushoutProdMap E i j po) p ↔ HasLLP V j (pullbackHomMap E i p pbH) := by
  constructor
  · intro hLLP probV
    let u1 : M.Hom (E.tensObj B K) X := (E.adjTensHom B X K).symm probV.top
    let u2 : M.Hom (E.tensObj A L) X := (E.adjTensHom A X L).symm (V.comp pbH.fst probV.bot)
    have hcomp_po : M.comp u2 (E.tensMapR A j) = M.comp u1 (E.tensMapL i K) := by
      dsimp only [u1, u2]
      rw [adjTensHom_symm_nat_K, adjTensHom_symm_nat_X]
      congr 1
      calc
        V.comp (V.comp pbH.fst probV.bot) j
            = V.comp pbH.fst (V.comp probV.bot j) := (V.comp_assoc _ _ _).symm
        _ = V.comp pbH.fst (V.comp (pullbackHomMap E i p pbH) probV.top) := by rw [probV.comm]
        _ = V.comp (V.comp pbH.fst (pullbackHomMap E i p pbH)) probV.top := V.comp_assoc _ _ _
        _ = V.comp (E.homMapL i X) probV.top := by
              dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_left]
    let topM : M.Hom po.apex X := po.isPushout.desc u2 u1 hcomp_po
    let botM : M.Hom (E.tensObj B L) Y := (E.adjTensHom B Y L).symm (V.comp pbH.snd probV.bot)
    have hcommM : M.comp p topM = M.comp botM (pushoutProdMap E i j po) := by
      have hsq : M.comp (M.comp p u2) (E.tensMapR A j) = M.comp (M.comp p u1) (E.tensMapL i K) := by
        rw [← M.comp_assoc, hcomp_po, M.comp_assoc]
      have hl1 : M.comp (M.comp p topM) po.inl = M.comp p u2 := by
        rw [← M.comp_assoc, po.isPushout.desc_left]
      have hr1 : M.comp (M.comp p topM) po.inr = M.comp p u1 := by
        rw [← M.comp_assoc, po.isPushout.desc_right]
      have hl2 : M.comp (M.comp botM (pushoutProdMap E i j po)) po.inl = M.comp p u2 := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left]
        dsimp only [botM, u2]
        rw [adjTensHom_symm_nat_X, adjTensHom_symm_nat_Y]
        congr 1
        rw [V.comp_assoc, V.comp_assoc, ← pbH.isPullback.comm]
      have hr2 : M.comp (M.comp botM (pushoutProdMap E i j po)) po.inr = M.comp p u1 := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right]
        dsimp only [botM, u1]
        rw [adjTensHom_symm_nat_K, adjTensHom_symm_nat_Y]
        congr 1
        calc
          V.comp (V.comp pbH.snd probV.bot) j
              = V.comp pbH.snd (V.comp probV.bot j) := (V.comp_assoc _ _ _).symm
          _ = V.comp pbH.snd (V.comp (pullbackHomMap E i p pbH) probV.top) := by rw [probV.comm]
          _ = V.comp (V.comp pbH.snd (pullbackHomMap E i p pbH)) probV.top := V.comp_assoc _ _ _
          _ = V.comp (E.homMapR B p) probV.top := by
                dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_right]
      have hu1 := po.isPushout.uniq (M.comp p u2) (M.comp p u1) hsq (M.comp p topM) hl1 hr1
      have hu2 := po.isPushout.uniq (M.comp p u2) (M.comp p u1) hsq
        (M.comp botM (pushoutProdMap E i j po)) hl2 hr2
      exact hu1.trans hu2.symm
    rcases hLLP ⟨topM, botM, hcommM⟩ with ⟨solM⟩
    refine ⟨⟨E.adjTensHom B X L solM.diag, ?_, ?_⟩⟩
    · rw [← E.adjTensHom_nat_K]
      have h1 : M.comp solM.diag (E.tensMapR B j) = u1 := by
        calc
          M.comp solM.diag (E.tensMapR B j)
              = M.comp solM.diag (M.comp (pushoutProdMap E i j po) po.inr) := by
                  dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right]
          _ = M.comp (M.comp solM.diag (pushoutProdMap E i j po)) po.inr := M.comp_assoc _ _ _
          _ = M.comp topM po.inr := by rw [solM.top_comm]
          _ = u1 := po.isPushout.desc_right _ _ _
      rw [h1]
      exact (E.adjTensHom B X K).apply_symm_apply probV.top
    · have hpb_comm : V.comp (E.homMapR A p) (V.comp pbH.fst probV.bot) =
          V.comp (E.homMapL i Y) (V.comp pbH.snd probV.bot) := by
        rw [V.comp_assoc, V.comp_assoc, pbH.isPullback.comm]
      have hfst : V.comp pbH.fst (V.comp (pullbackHomMap E i p pbH) (E.adjTensHom B X L solM.diag)) =
          V.comp pbH.fst probV.bot := by
        rw [V.comp_assoc]; dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_left, ← E.adjTensHom_nat_X]
        have h1 : M.comp solM.diag (E.tensMapL i L) = u2 := by
          calc
            M.comp solM.diag (E.tensMapL i L)
                = M.comp solM.diag (M.comp (pushoutProdMap E i j po) po.inl) := by
                    dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left]
            _ = M.comp (M.comp solM.diag (pushoutProdMap E i j po)) po.inl := M.comp_assoc _ _ _
            _ = M.comp topM po.inl := by rw [solM.top_comm]
            _ = u2 := po.isPushout.desc_left _ _ _
        rw [h1]
        exact (E.adjTensHom A X L).apply_symm_apply (V.comp pbH.fst probV.bot)
      have hsnd : V.comp pbH.snd (V.comp (pullbackHomMap E i p pbH) (E.adjTensHom B X L solM.diag)) =
          V.comp pbH.snd probV.bot := by
        rw [V.comp_assoc]; dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_right, ← E.adjTensHom_nat_Y,
          solM.bot_comm]
        exact (E.adjTensHom B Y L).apply_symm_apply (V.comp pbH.snd probV.bot)
      have hu1 := pbH.isPullback.uniq (V.comp pbH.fst probV.bot) (V.comp pbH.snd probV.bot)
        hpb_comm (V.comp (pullbackHomMap E i p pbH) (E.adjTensHom B X L solM.diag)) hfst hsnd
      have hu2 := pbH.isPullback.uniq (V.comp pbH.fst probV.bot) (V.comp pbH.snd probV.bot)
        hpb_comm probV.bot rfl rfl
      exact hu1.trans hu2.symm
  · intro hLLP probM
    let uV : V.Hom K (E.homObj B X) := E.adjTensHom B X K (M.comp probM.top po.inr)
    let v1 : V.Hom L (E.homObj A X) := E.adjTensHom A X L (M.comp probM.top po.inl)
    let v2 : V.Hom L (E.homObj B Y) := E.adjTensHom B Y L probM.bot
    have hpb_sq : V.comp (E.homMapR A p) v1 = V.comp (E.homMapL i Y) v2 := by
      dsimp only [v1, v2]
      rw [← E.adjTensHom_nat_Y, ← E.adjTensHom_nat_X]
      congr 1
      calc
        M.comp p (M.comp probM.top po.inl)
            = M.comp (M.comp p probM.top) po.inl := M.comp_assoc _ _ _
        _ = M.comp (M.comp probM.bot (pushoutProdMap E i j po)) po.inl := by rw [probM.comm]
        _ = M.comp probM.bot (M.comp (pushoutProdMap E i j po) po.inl) := (M.comp_assoc _ _ _).symm
        _ = M.comp probM.bot (E.tensMapL i L) := by
              dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left]
    let vV : V.Hom L pbH.apex := pbH.isPullback.lift v1 v2 hpb_sq
    have hcommV : V.comp (pullbackHomMap E i p pbH) uV = V.comp vV j := by
      have hsq : V.comp (E.homMapR A p) (V.comp v1 j) = V.comp (E.homMapL i Y) (V.comp v2 j) := by
        rw [V.comp_assoc, V.comp_assoc, hpb_sq]
      have hl1 : V.comp pbH.fst (V.comp (pullbackHomMap E i p pbH) uV) = V.comp v1 j := by
        rw [V.comp_assoc]; dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_left]
        dsimp only [uV, v1]
        rw [← E.adjTensHom_nat_X, ← E.adjTensHom_nat_K]
        congr 1
        rw [← M.comp_assoc, ← M.comp_assoc, po.isPushout.comm]
      have hr1 : V.comp pbH.snd (V.comp (pullbackHomMap E i p pbH) uV) = V.comp v2 j := by
        rw [V.comp_assoc]; dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_right]
        dsimp only [uV, v2]
        rw [← E.adjTensHom_nat_Y, ← E.adjTensHom_nat_K]
        congr 1
        calc
          M.comp p (M.comp probM.top po.inr)
              = M.comp (M.comp p probM.top) po.inr := M.comp_assoc _ _ _
          _ = M.comp (M.comp probM.bot (pushoutProdMap E i j po)) po.inr := by rw [probM.comm]
          _ = M.comp probM.bot (M.comp (pushoutProdMap E i j po) po.inr) := (M.comp_assoc _ _ _).symm
          _ = M.comp probM.bot (E.tensMapR B j) := by
                dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right]
      have hl2 : V.comp pbH.fst (V.comp vV j) = V.comp v1 j := by
        rw [V.comp_assoc, pbH.isPullback.lift_left]
      have hr2 : V.comp pbH.snd (V.comp vV j) = V.comp v2 j := by
        rw [V.comp_assoc, pbH.isPullback.lift_right]
      have hu1 := pbH.isPullback.uniq (V.comp v1 j) (V.comp v2 j) hsq
        (V.comp (pullbackHomMap E i p pbH) uV) hl1 hr1
      have hu2 := pbH.isPullback.uniq (V.comp v1 j) (V.comp v2 j) hsq (V.comp vV j) hl2 hr2
      exact hu1.trans hu2.symm
    rcases hLLP ⟨uV, vV, hcommV⟩ with ⟨solV⟩
    refine ⟨⟨(E.adjTensHom B X L).symm solV.diag, ?_, ?_⟩⟩
    · have hsq : M.comp (M.comp probM.top po.inl) (E.tensMapR A j) =
          M.comp (M.comp probM.top po.inr) (E.tensMapL i K) := by
        rw [← M.comp_assoc, ← M.comp_assoc, po.isPushout.comm]
      have hl : M.comp (M.comp ((E.adjTensHom B X L).symm solV.diag) (pushoutProdMap E i j po)) po.inl =
          M.comp probM.top po.inl := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left, adjTensHom_symm_nat_X]
        have h1 : V.comp (E.homMapL i X) solV.diag = v1 := by
          calc
            V.comp (E.homMapL i X) solV.diag
                = V.comp (V.comp pbH.fst (pullbackHomMap E i p pbH)) solV.diag := by
                    dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_left]
            _ = V.comp pbH.fst (V.comp (pullbackHomMap E i p pbH) solV.diag) := (V.comp_assoc _ _ _).symm
            _ = V.comp pbH.fst vV := by rw [solV.bot_comm]
            _ = v1 := pbH.isPullback.lift_left _ _ _
        rw [h1]
        exact (E.adjTensHom A X L).symm_apply_apply (M.comp probM.top po.inl)
      have hr : M.comp (M.comp ((E.adjTensHom B X L).symm solV.diag) (pushoutProdMap E i j po)) po.inr =
          M.comp probM.top po.inr := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right, adjTensHom_symm_nat_K,
          solV.top_comm]
        exact (E.adjTensHom B X K).symm_apply_apply (M.comp probM.top po.inr)
      have hu1 := po.isPushout.uniq (M.comp probM.top po.inl) (M.comp probM.top po.inr) hsq
        (M.comp ((E.adjTensHom B X L).symm solV.diag) (pushoutProdMap E i j po)) hl hr
      have hu2 := po.isPushout.uniq (M.comp probM.top po.inl) (M.comp probM.top po.inr) hsq
        probM.top rfl rfl
      exact hu1.trans hu2.symm
    · rw [adjTensHom_symm_nat_Y]
      have h1 : V.comp (E.homMapR B p) solV.diag = v2 := by
        calc
          V.comp (E.homMapR B p) solV.diag
              = V.comp (V.comp pbH.snd (pullbackHomMap E i p pbH)) solV.diag := by
                  dsimp only [pullbackHomMap]; rw [pbH.isPullback.lift_right]
          _ = V.comp pbH.snd (V.comp (pullbackHomMap E i p pbH) solV.diag) := (V.comp_assoc _ _ _).symm
          _ = V.comp pbH.snd vV := by rw [solV.bot_comm]
          _ = v2 := pbH.isPullback.lift_right _ _ _
      rw [h1]
      exact (E.adjTensHom B Y L).symm_apply_apply probM.bot

private theorem llp_pushoutProd_iff_pullbackCot {V M : SmallCat} (E : EnrichedM6 V M)
    {A B X Y : M.Obj} (i : M.Hom A B) {K L : V.Obj} (j : V.Hom K L) (p : M.Hom X Y)
    (po : PushoutSquare M (E.tensMapR A j) (E.tensMapL i K))
    (pbC : PullbackSquare M (E.cotMapL p K) (E.cotMapR Y j)) :
    HasLLP M (pushoutProdMap E i j po) p ↔ HasLLP M i (pullbackCotMap E j p pbC) := by
  constructor
  · intro hLLP probC
    let u2 : M.Hom (E.tensObj A L) X := (E.adjTensCot A X L).symm probC.top
    let u1 : M.Hom (E.tensObj B K) X := (E.adjTensCot B X K).symm (M.comp pbC.fst probC.bot)
    have hcomp_po : M.comp u2 (E.tensMapR A j) = M.comp u1 (E.tensMapL i K) := by
      dsimp only [u1, u2]
      rw [adjTensCot_symm_nat_K, adjTensCot_symm_nat_X]
      congr 1
      calc
        M.comp (E.cotMapR X j) probC.top
            = M.comp (M.comp pbC.fst (pullbackCotMap E j p pbC)) probC.top := by
                dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_left]
        _ = M.comp pbC.fst (M.comp (pullbackCotMap E j p pbC) probC.top) := (M.comp_assoc _ _ _).symm
        _ = M.comp pbC.fst (M.comp probC.bot i) := by rw [probC.comm]
        _ = M.comp (M.comp pbC.fst probC.bot) i := M.comp_assoc _ _ _
    let topM : M.Hom po.apex X := po.isPushout.desc u2 u1 hcomp_po
    let botM : M.Hom (E.tensObj B L) Y := (E.adjTensCot B Y L).symm (M.comp pbC.snd probC.bot)
    have hcommM : M.comp p topM = M.comp botM (pushoutProdMap E i j po) := by
      have hsq : M.comp (M.comp p u2) (E.tensMapR A j) = M.comp (M.comp p u1) (E.tensMapL i K) := by
        rw [← M.comp_assoc, hcomp_po, M.comp_assoc]
      have hl1 : M.comp (M.comp p topM) po.inl = M.comp p u2 := by
        rw [← M.comp_assoc, po.isPushout.desc_left]
      have hr1 : M.comp (M.comp p topM) po.inr = M.comp p u1 := by
        rw [← M.comp_assoc, po.isPushout.desc_right]
      have hl2 : M.comp (M.comp botM (pushoutProdMap E i j po)) po.inl = M.comp p u2 := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left]
        dsimp only [botM, u2]
        rw [adjTensCot_symm_nat_X, adjTensCot_symm_nat_Y]
        congr 1
        calc
          M.comp (M.comp pbC.snd probC.bot) i
              = M.comp pbC.snd (M.comp probC.bot i) := (M.comp_assoc _ _ _).symm
          _ = M.comp pbC.snd (M.comp (pullbackCotMap E j p pbC) probC.top) := by rw [probC.comm]
          _ = M.comp (M.comp pbC.snd (pullbackCotMap E j p pbC)) probC.top := M.comp_assoc _ _ _
          _ = M.comp (E.cotMapL p L) probC.top := by
                dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_right]
      have hr2 : M.comp (M.comp botM (pushoutProdMap E i j po)) po.inr = M.comp p u1 := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right]
        dsimp only [botM, u1]
        rw [adjTensCot_symm_nat_K, adjTensCot_symm_nat_Y]
        congr 1
        rw [M.comp_assoc, M.comp_assoc, ← pbC.isPullback.comm]
      have hu1 := po.isPushout.uniq (M.comp p u2) (M.comp p u1) hsq (M.comp p topM) hl1 hr1
      have hu2 := po.isPushout.uniq (M.comp p u2) (M.comp p u1) hsq
        (M.comp botM (pushoutProdMap E i j po)) hl2 hr2
      exact hu1.trans hu2.symm
    rcases hLLP ⟨topM, botM, hcommM⟩ with ⟨solM⟩
    refine ⟨⟨E.adjTensCot B X L solM.diag, ?_, ?_⟩⟩
    · rw [← E.adjTensCot_nat_X]
      have h1 : M.comp solM.diag (E.tensMapL i L) = u2 := by
        calc
          M.comp solM.diag (E.tensMapL i L)
              = M.comp solM.diag (M.comp (pushoutProdMap E i j po) po.inl) := by
                  dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left]
          _ = M.comp (M.comp solM.diag (pushoutProdMap E i j po)) po.inl := M.comp_assoc _ _ _
          _ = M.comp topM po.inl := by rw [solM.top_comm]
          _ = u2 := po.isPushout.desc_left _ _ _
      rw [h1]
      exact (E.adjTensCot A X L).apply_symm_apply probC.top
    · have hpb_comm : M.comp (E.cotMapL p K) (M.comp pbC.fst probC.bot) =
          M.comp (E.cotMapR Y j) (M.comp pbC.snd probC.bot) := by
        rw [M.comp_assoc, M.comp_assoc, pbC.isPullback.comm]
      have hfst : M.comp pbC.fst (M.comp (pullbackCotMap E j p pbC) (E.adjTensCot B X L solM.diag)) =
          M.comp pbC.fst probC.bot := by
        rw [M.comp_assoc]; dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_left, ← E.adjTensCot_nat_K]
        have h1 : M.comp solM.diag (E.tensMapR B j) = u1 := by
          calc
            M.comp solM.diag (E.tensMapR B j)
                = M.comp solM.diag (M.comp (pushoutProdMap E i j po) po.inr) := by
                    dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right]
            _ = M.comp (M.comp solM.diag (pushoutProdMap E i j po)) po.inr := M.comp_assoc _ _ _
            _ = M.comp topM po.inr := by rw [solM.top_comm]
            _ = u1 := po.isPushout.desc_right _ _ _
        rw [h1]
        exact (E.adjTensCot B X K).apply_symm_apply (M.comp pbC.fst probC.bot)
      have hsnd : M.comp pbC.snd (M.comp (pullbackCotMap E j p pbC) (E.adjTensCot B X L solM.diag)) =
          M.comp pbC.snd probC.bot := by
        rw [M.comp_assoc]; dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_right, ← E.adjTensCot_nat_Y,
          solM.bot_comm]
        exact (E.adjTensCot B Y L).apply_symm_apply (M.comp pbC.snd probC.bot)
      have hu1 := pbC.isPullback.uniq (M.comp pbC.fst probC.bot) (M.comp pbC.snd probC.bot)
        hpb_comm (M.comp (pullbackCotMap E j p pbC) (E.adjTensCot B X L solM.diag)) hfst hsnd
      have hu2 := pbC.isPullback.uniq (M.comp pbC.fst probC.bot) (M.comp pbC.snd probC.bot)
        hpb_comm probC.bot rfl rfl
      exact hu1.trans hu2.symm
  · intro hLLP probM
    let uC : M.Hom A (E.cotObj X L) := E.adjTensCot A X L (M.comp probM.top po.inl)
    let v1 : M.Hom B (E.cotObj X K) := E.adjTensCot B X K (M.comp probM.top po.inr)
    let v2 : M.Hom B (E.cotObj Y L) := E.adjTensCot B Y L probM.bot
    have hpb_sq : M.comp (E.cotMapL p K) v1 = M.comp (E.cotMapR Y j) v2 := by
      dsimp only [v1, v2]
      rw [← E.adjTensCot_nat_Y, ← E.adjTensCot_nat_K]
      congr 1
      calc
        M.comp p (M.comp probM.top po.inr)
            = M.comp (M.comp p probM.top) po.inr := M.comp_assoc _ _ _
        _ = M.comp (M.comp probM.bot (pushoutProdMap E i j po)) po.inr := by rw [probM.comm]
        _ = M.comp probM.bot (M.comp (pushoutProdMap E i j po) po.inr) := (M.comp_assoc _ _ _).symm
        _ = M.comp probM.bot (E.tensMapR B j) := by
              dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right]
    let vC : M.Hom B pbC.apex := pbC.isPullback.lift v1 v2 hpb_sq
    have hcommC : M.comp (pullbackCotMap E j p pbC) uC = M.comp vC i := by
      have hsq : M.comp (E.cotMapL p K) (M.comp v1 i) = M.comp (E.cotMapR Y j) (M.comp v2 i) := by
        rw [M.comp_assoc, M.comp_assoc, hpb_sq]
      have hl1 : M.comp pbC.fst (M.comp (pullbackCotMap E j p pbC) uC) = M.comp v1 i := by
        rw [M.comp_assoc]; dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_left]
        dsimp only [uC, v1]
        rw [← E.adjTensCot_nat_K, ← E.adjTensCot_nat_X]
        congr 1
        rw [← M.comp_assoc, ← M.comp_assoc, po.isPushout.comm]
      have hr1 : M.comp pbC.snd (M.comp (pullbackCotMap E j p pbC) uC) = M.comp v2 i := by
        rw [M.comp_assoc]; dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_right]
        dsimp only [uC, v2]
        rw [← E.adjTensCot_nat_Y, ← E.adjTensCot_nat_X]
        congr 1
        calc
          M.comp p (M.comp probM.top po.inl)
              = M.comp (M.comp p probM.top) po.inl := M.comp_assoc _ _ _
          _ = M.comp (M.comp probM.bot (pushoutProdMap E i j po)) po.inl := by rw [probM.comm]
          _ = M.comp probM.bot (M.comp (pushoutProdMap E i j po) po.inl) := (M.comp_assoc _ _ _).symm
          _ = M.comp probM.bot (E.tensMapL i L) := by
                dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left]
      have hl2 : M.comp pbC.fst (M.comp vC i) = M.comp v1 i := by
        rw [M.comp_assoc, pbC.isPullback.lift_left]
      have hr2 : M.comp pbC.snd (M.comp vC i) = M.comp v2 i := by
        rw [M.comp_assoc, pbC.isPullback.lift_right]
      have hu1 := pbC.isPullback.uniq (M.comp v1 i) (M.comp v2 i) hsq
        (M.comp (pullbackCotMap E j p pbC) uC) hl1 hr1
      have hu2 := pbC.isPullback.uniq (M.comp v1 i) (M.comp v2 i) hsq (M.comp vC i) hl2 hr2
      exact hu1.trans hu2.symm
    rcases hLLP ⟨uC, vC, hcommC⟩ with ⟨solC⟩
    refine ⟨⟨(E.adjTensCot B X L).symm solC.diag, ?_, ?_⟩⟩
    · have hsq : M.comp (M.comp probM.top po.inl) (E.tensMapR A j) =
          M.comp (M.comp probM.top po.inr) (E.tensMapL i K) := by
        rw [← M.comp_assoc, ← M.comp_assoc, po.isPushout.comm]
      have hl : M.comp (M.comp ((E.adjTensCot B X L).symm solC.diag) (pushoutProdMap E i j po)) po.inl =
          M.comp probM.top po.inl := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_left, adjTensCot_symm_nat_X,
          solC.top_comm]
        exact (E.adjTensCot A X L).symm_apply_apply (M.comp probM.top po.inl)
      have hr : M.comp (M.comp ((E.adjTensCot B X L).symm solC.diag) (pushoutProdMap E i j po)) po.inr =
          M.comp probM.top po.inr := by
        rw [← M.comp_assoc]; dsimp only [pushoutProdMap]; rw [po.isPushout.desc_right, adjTensCot_symm_nat_K]
        have h1 : M.comp (E.cotMapR X j) solC.diag = v1 := by
          calc
            M.comp (E.cotMapR X j) solC.diag
                = M.comp (M.comp pbC.fst (pullbackCotMap E j p pbC)) solC.diag := by
                    dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_left]
            _ = M.comp pbC.fst (M.comp (pullbackCotMap E j p pbC) solC.diag) := (M.comp_assoc _ _ _).symm
            _ = M.comp pbC.fst vC := by rw [solC.bot_comm]
            _ = v1 := pbC.isPullback.lift_left _ _ _
        rw [h1]
        exact (E.adjTensCot B X K).symm_apply_apply (M.comp probM.top po.inr)
      have hu1 := po.isPushout.uniq (M.comp probM.top po.inl) (M.comp probM.top po.inr) hsq
        (M.comp ((E.adjTensCot B X L).symm solC.diag) (pushoutProdMap E i j po)) hl hr
      have hu2 := po.isPushout.uniq (M.comp probM.top po.inl) (M.comp probM.top po.inr) hsq
        probM.top rfl rfl
      exact hu1.trans hu2.symm
    · rw [adjTensCot_symm_nat_Y]
      have h1 : M.comp (E.cotMapL p L) solC.diag = v2 := by
        calc
          M.comp (E.cotMapL p L) solC.diag
              = M.comp (M.comp pbC.snd (pullbackCotMap E j p pbC)) solC.diag := by
                  dsimp only [pullbackCotMap]; rw [pbC.isPullback.lift_right]
          _ = M.comp pbC.snd (M.comp (pullbackCotMap E j p pbC) solC.diag) := (M.comp_assoc _ _ _).symm
          _ = M.comp pbC.snd vC := by rw [solC.bot_comm]
          _ = v2 := pbC.isPullback.lift_right _ _ _
      rw [h1]
      exact (E.adjTensCot B Y L).symm_apply_apply probM.bot

/-! ## Part 2: Three-Way Equivalence of Hirschhorn Axiom M7 -/

private theorem m7_pp_iff_ph {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M)
    (E : EnrichedM6 V M) (hPO : HasPushouts M) (hPBV : HasPullbacks V) :
    SatisfiesM7_PushoutProd MV MM E ↔ SatisfiesM7_PullbackHom MV MM E := by
  constructor
  · intro hPP A B X Y i p pbH hi hp
    have hFib : MV.Fib (pullbackHomMap E i p pbH) := by
      rw [← MV.fib_eq, MV.wfs_tcof_fib.right_char]
      intro K L j hj
      rw [MV.tcof_eq] at hj
      rcases hPO (E.tensMapR A j) (E.tensMapL i K) with ⟨po⟩
      rw [← llp_pushoutProd_iff_pullbackHom E i j p po pbH]
      have h1 := hPP i j po hi hj.1
      have htc : MM.wfs_tcof_fib.L (pushoutProdMap E i j po) :=
        (MM.tcof_eq _).2 ⟨h1.1, h1.2 (Or.inr hj.2)⟩
      exact (MM.wfs_tcof_fib.left_char _).1 htc p ((MM.fib_eq p).2 hp)
    refine ⟨hFib, fun hor => ?_⟩
    have hTF : MV.wfs_cof_tfib.R (pullbackHomMap E i p pbH) := by
      rw [MV.wfs_cof_tfib.right_char]
      intro K L j hj
      rw [MV.cof_eq] at hj
      rcases hPO (E.tensMapR A j) (E.tensMapL i K) with ⟨po⟩
      rw [← llp_pushoutProd_iff_pullbackHom E i j p po pbH]
      have h1 := hPP i j po hi hj
      rcases hor with hwi | hwp
      · have htc : MM.wfs_tcof_fib.L (pushoutProdMap E i j po) :=
          (MM.tcof_eq _).2 ⟨h1.1, h1.2 (Or.inl hwi)⟩
        exact (MM.wfs_tcof_fib.left_char _).1 htc p ((MM.fib_eq p).2 hp)
      · have hc : MM.wfs_cof_tfib.L (pushoutProdMap E i j po) := (MM.cof_eq _).2 h1.1
        exact (MM.wfs_cof_tfib.left_char _).1 hc p ((MM.tfib_eq p).2 ⟨hp, hwp⟩)
    exact ((MV.tfib_eq _).1 hTF).2
  · intro hPH A B i K L j po hi hj
    have hCof : MM.Cof (pushoutProdMap E i j po) := by
      rw [← MM.cof_eq, MM.wfs_cof_tfib.left_char]
      intro X Y p hp
      rw [MM.tfib_eq] at hp
      rcases hPBV (E.homMapR A p) (E.homMapL i Y) with ⟨pbH⟩
      rw [llp_pushoutProd_iff_pullbackHom E i j p po pbH]
      have h1 := hPH i p pbH hi hp.1
      have htf : MV.wfs_cof_tfib.R (pullbackHomMap E i p pbH) :=
        (MV.tfib_eq _).2 ⟨h1.1, h1.2 (Or.inr hp.2)⟩
      exact (MV.wfs_cof_tfib.right_char _).1 htf j ((MV.cof_eq j).2 hj)
    refine ⟨hCof, fun hor => ?_⟩
    have hTC : MM.wfs_tcof_fib.L (pushoutProdMap E i j po) := by
      rw [MM.wfs_tcof_fib.left_char]
      intro X Y p hp
      rw [MM.fib_eq] at hp
      rcases hPBV (E.homMapR A p) (E.homMapL i Y) with ⟨pbH⟩
      rw [llp_pushoutProd_iff_pullbackHom E i j p po pbH]
      have h1 := hPH i p pbH hi hp
      rcases hor with hwi | hwj
      · have htf : MV.wfs_cof_tfib.R (pullbackHomMap E i p pbH) :=
          (MV.tfib_eq _).2 ⟨h1.1, h1.2 (Or.inl hwi)⟩
        exact (MV.wfs_cof_tfib.right_char _).1 htf j ((MV.cof_eq j).2 hj)
      · have hf : MV.wfs_tcof_fib.R (pullbackHomMap E i p pbH) := (MV.fib_eq _).2 h1.1
        exact (MV.wfs_tcof_fib.right_char _).1 hf j ((MV.tcof_eq j).2 ⟨hj, hwj⟩)
    exact ((MM.tcof_eq _).1 hTC).2

private theorem m7_pp_iff_pc {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M)
    (E : EnrichedM6 V M) (hPO : HasPushouts M) (hPBM : HasPullbacks M) :
    SatisfiesM7_PushoutProd MV MM E ↔ SatisfiesM7_PullbackCot MV MM E := by
  constructor
  · intro hPP K L j X Y p pbC hj hp
    have hFib : MM.Fib (pullbackCotMap E j p pbC) := by
      rw [← MM.fib_eq, MM.wfs_tcof_fib.right_char]
      intro A B i hi
      rw [MM.tcof_eq] at hi
      rcases hPO (E.tensMapR A j) (E.tensMapL i K) with ⟨po⟩
      rw [← llp_pushoutProd_iff_pullbackCot E i j p po pbC]
      have h1 := hPP i j po hi.1 hj
      have htc : MM.wfs_tcof_fib.L (pushoutProdMap E i j po) :=
        (MM.tcof_eq _).2 ⟨h1.1, h1.2 (Or.inl hi.2)⟩
      exact (MM.wfs_tcof_fib.left_char _).1 htc p ((MM.fib_eq p).2 hp)
    refine ⟨hFib, fun hor => ?_⟩
    have hTF : MM.wfs_cof_tfib.R (pullbackCotMap E j p pbC) := by
      rw [MM.wfs_cof_tfib.right_char]
      intro A B i hi
      rw [MM.cof_eq] at hi
      rcases hPO (E.tensMapR A j) (E.tensMapL i K) with ⟨po⟩
      rw [← llp_pushoutProd_iff_pullbackCot E i j p po pbC]
      have h1 := hPP i j po hi hj
      rcases hor with hwj | hwp
      · have htc : MM.wfs_tcof_fib.L (pushoutProdMap E i j po) :=
          (MM.tcof_eq _).2 ⟨h1.1, h1.2 (Or.inr hwj)⟩
        exact (MM.wfs_tcof_fib.left_char _).1 htc p ((MM.fib_eq p).2 hp)
      · have hc : MM.wfs_cof_tfib.L (pushoutProdMap E i j po) := (MM.cof_eq _).2 h1.1
        exact (MM.wfs_cof_tfib.left_char _).1 hc p ((MM.tfib_eq p).2 ⟨hp, hwp⟩)
    exact ((MM.tfib_eq _).1 hTF).2
  · intro hPC A B i K L j po hi hj
    have hCof : MM.Cof (pushoutProdMap E i j po) := by
      rw [← MM.cof_eq, MM.wfs_cof_tfib.left_char]
      intro X Y p hp
      rw [MM.tfib_eq] at hp
      rcases hPBM (E.cotMapL p K) (E.cotMapR Y j) with ⟨pbC⟩
      rw [llp_pushoutProd_iff_pullbackCot E i j p po pbC]
      have h1 := hPC j p pbC hj hp.1
      have htf : MM.wfs_cof_tfib.R (pullbackCotMap E j p pbC) :=
        (MM.tfib_eq _).2 ⟨h1.1, h1.2 (Or.inr hp.2)⟩
      exact (MM.wfs_cof_tfib.right_char _).1 htf i ((MM.cof_eq i).2 hi)
    refine ⟨hCof, fun hor => ?_⟩
    have hTC : MM.wfs_tcof_fib.L (pushoutProdMap E i j po) := by
      rw [MM.wfs_tcof_fib.left_char]
      intro X Y p hp
      rw [MM.fib_eq] at hp
      rcases hPBM (E.cotMapL p K) (E.cotMapR Y j) with ⟨pbC⟩
      rw [llp_pushoutProd_iff_pullbackCot E i j p po pbC]
      have h1 := hPC j p pbC hj hp
      rcases hor with hwi | hwj
      · have hf : MM.wfs_tcof_fib.R (pullbackCotMap E j p pbC) := (MM.fib_eq _).2 h1.1
        exact (MM.wfs_tcof_fib.right_char _).1 hf i ((MM.tcof_eq i).2 ⟨hi, hwi⟩)
      · have htf : MM.wfs_cof_tfib.R (pullbackCotMap E j p pbC) :=
          (MM.tfib_eq _).2 ⟨h1.1, h1.2 (Or.inl hwj)⟩
        exact (MM.wfs_cof_tfib.right_char _).1 htf i ((MM.cof_eq i).2 hi)
    exact ((MM.tcof_eq _).1 hTC).2

/-! ## Part 3: Homotopy Function Spaces from M6 + M7 -/

private def homObj_init_terminal {V M : SmallCat} (MM : ModelCat M) (E : EnrichedM6 V M)
    (Y : M.Obj) : IsTerminal V (E.homObj MM.init.obj Y) where
  toTerm := fun K =>
    E.adjTensHom MM.init.obj Y K
      ((E.adjTensCot MM.init.obj Y K).symm (MM.init.isInitial.fromInit (E.cotObj Y K)))
  uniq := fun {K} f => by
    apply (E.adjTensHom MM.init.obj Y K).symm.injective
    apply (E.adjTensCot MM.init.obj Y K).injective
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact MM.init.isInitial.uniq _

private def homObj_term_terminal {V M : SmallCat} (MM : ModelCat M) (E : EnrichedM6 V M)
    (X : M.Obj) : IsTerminal V (E.homObj X MM.term.obj) where
  toTerm := fun K =>
    E.adjTensHom X MM.term.obj K (MM.term.isTerminal.toTerm (E.tensObj X K))
  uniq := fun {K} f => by
    apply (E.adjTensHom X MM.term.obj K).symm.injective
    rw [Equiv.symm_apply_apply]
    exact MM.term.isTerminal.uniq _

private theorem homotopy_function_spaces {V M : SmallCat} (MV : ModelCat V) (MM : ModelCat M)
    (E : EnrichedM6 V M) (hM7 : SatisfiesM7_PullbackHom MV MM E) :
    (∀ (X Y : M.Obj), IsCofibrant MM X -> IsFibrant MM Y ->
      IsFibrant MV (E.homObj X Y)) ∧
    (∀ {X X' : M.Obj} (f : M.Hom X X') (Y : M.Obj),
      MM.Cof f -> MM.WE f -> IsFibrant MM Y ->
      MV.Fib (E.homMapL f Y) ∧ MV.WE (E.homMapL f Y)) ∧
    (∀ (X : M.Obj) {Y Y' : M.Obj} (p : M.Hom Y Y'),
      IsCofibrant MM X -> MM.Fib p -> MM.WE p ->
      MV.Fib (E.homMapR X p) ∧ MV.WE (E.homMapR X p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY
    let i := MM.init.isInitial.fromInit X
    let p := MM.term.isTerminal.toTerm Y
    let t1 := homObj_init_terminal MM E Y
    let t2 := homObj_term_terminal MM E X
    let t3 := homObj_term_terminal MM E MM.init.obj
    let pb : PullbackSquare V (E.homMapR MM.init.obj p) (E.homMapL i MM.term.obj) :=
      { apex := MV.term.obj
        fst := t1.toTerm MV.term.obj
        snd := t2.toTerm MV.term.obj
        isPullback :=
          { comm := by rw [t3.uniq (V.comp _ _), t3.uniq (V.comp _ _)]
            lift := fun {Z} _ _ _ => MV.term.isTerminal.toTerm Z
            lift_left := fun {Z} u _ _ => by rw [t1.uniq (V.comp _ _), t1.uniq u]
            lift_right := fun {Z} _ v _ => by rw [t2.uniq (V.comp _ _), t2.uniq v]
            uniq := fun {Z} _ _ _ m _ _ => MV.term.isTerminal.uniq m } }
    have hEq : pullbackHomMap E i p pb = MV.term.isTerminal.toTerm (E.homObj X Y) :=
      MV.term.isTerminal.uniq _
    have hFib := (hM7 i p pb hX hY).1
    rw [hEq] at hFib
    exact hFib
  · intro X X' f Y hCf hWf hY
    let p := MM.term.isTerminal.toTerm Y
    let t1 := homObj_term_terminal MM E X
    let t2 := homObj_term_terminal MM E X'
    let pb : PullbackSquare V (E.homMapR X p) (E.homMapL f MM.term.obj) :=
      { apex := E.homObj X Y
        fst := V.id (E.homObj X Y)
        snd := t2.toTerm (E.homObj X Y)
        isPullback :=
          { comm := by rw [t1.uniq (V.comp _ _), t1.uniq (V.comp _ _)]
            lift := fun {Z} u _ _ => u
            lift_left := fun {Z} u _ _ => V.id_comp u
            lift_right := fun {Z} _ v _ => by rw [t2.uniq (V.comp _ _), t2.uniq v]
            uniq := fun {Z} u _ _ m hm _ => by rw [← V.id_comp m, hm] } }
    have hEq : pullbackHomMap E f p pb = E.homMapL f Y := by
      have h := pb.isPullback.lift_left (E.homMapL f Y) (E.homMapR X' p) (E.hom_interchange f p).symm
      rw [V.id_comp] at h
      exact h
    have hRes := hM7 f p pb hCf hY
    rw [hEq] at hRes
    exact ⟨hRes.1, hRes.2 (Or.inl hWf)⟩
  · intro X Y Y' p hX hFp hWp
    let i := MM.init.isInitial.fromInit X
    let t1 := homObj_init_terminal MM E Y
    let t2 := homObj_init_terminal MM E Y'
    let pb : PullbackSquare V (E.homMapR MM.init.obj p) (E.homMapL i Y') :=
      { apex := E.homObj X Y'
        fst := t1.toTerm (E.homObj X Y')
        snd := V.id (E.homObj X Y')
        isPullback :=
          { comm := by rw [t2.uniq (V.comp _ _), t2.uniq (V.comp _ _)]
            lift := fun {Z} _ v _ => v
            lift_left := fun {Z} u _ _ => by rw [t1.uniq (V.comp _ _), t1.uniq u]
            lift_right := fun {Z} _ v _ => V.id_comp v
            uniq := fun {Z} _ v _ m _ hm => by rw [← V.id_comp m, hm] } }
    have hEq : pullbackHomMap E i p pb = E.homMapR X p := by
      have h := pb.isPullback.lift_right (E.homMapL i Y) (E.homMapR X p) (E.hom_interchange i p).symm
      rw [V.id_comp] at h
      exact h
    have hRes := hM7 i p pb hX hFp
    rw [hEq] at hRes
    exact ⟨hRes.1, hRes.2 (Or.inr hWp)⟩

/-! ## Part 4: The Cubical Cartesian Obstruction (9 vs 8 One-Cubes) -/

private theorem boxHom_ext {m n : Nat} {f g : BoxHom m n}
    (h : ∀ k : Fin n, f.coord k = g.coord k) : f = g := by
  cases f with
  | mk cf mf =>
    cases g with
    | mk cg mg =>
      have hfun : cf = cg := funext h
      subst hfun
      rfl

private def boxHom11EquivFin3 : BoxHom 1 1 ≃ Fin 3 where
  toFun := fun f =>
    match f.coord ⟨0, by decide⟩ with
    | Sum.inl false => ⟨0, by decide⟩
    | Sum.inl true => ⟨1, by decide⟩
    | Sum.inr _ => ⟨2, by decide⟩
  invFun := fun k =>
    match k.val with
    | 0 => { coord := fun _ => Sum.inl false
             mono := fun _ _ _ _ _ h1 _ => by cases h1 }
    | 1 => { coord := fun _ => Sum.inl true
             mono := fun _ _ _ _ _ h1 _ => by cases h1 }
    | _ => boxId 1
  left_inv := fun f => by
    apply boxHom_ext
    intro k
    have hk : k = ⟨0, by decide⟩ := by
      rcases k with ⟨v, hv⟩
      apply Fin.ext; dsimp only; omega
    subst hk
    dsimp only
    cases hc : f.coord ⟨0, by decide⟩ with
    | inl b => cases b <;> rfl
    | inr i =>
      have hi : i = ⟨0, by decide⟩ := by
        rcases i with ⟨v, hv⟩
        apply Fin.ext; dsimp only; omega
      subst hi
      rfl
  right_inv := fun k => by
    rcases k with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, hv => omega

private def fin3ProdFin3EquivFin9 : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun := fun k => (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv := fun ⟨k, hk⟩ => by
    apply Fin.ext
    dsimp only
    omega

private def prodCube11EquivFin9 : (cubicalProd (stdCube 1) (stdCube 1)).obj 1 ≃ Fin 9 where
  toFun := fun p => fin3ProdFin3EquivFin9 (boxHom11EquivFin3 p.1, boxHom11EquivFin3 p.2)
  invFun := fun k =>
    let q := fin3ProdFin3EquivFin9.symm k
    (boxHom11EquivFin3.symm q.1, boxHom11EquivFin3.symm q.2)
  left_inv := fun ⟨p1, p2⟩ => by
    dsimp only
    rw [fin3ProdFin3EquivFin9.symm_apply_apply]
    exact Prod.ext (boxHom11EquivFin3.symm_apply_apply p1) (boxHom11EquivFin3.symm_apply_apply p2)
  right_inv := fun k => by
    dsimp only
    rw [boxHom11EquivFin3.apply_symm_apply, boxHom11EquivFin3.apply_symm_apply]
    exact fin3ProdFin3EquivFin9.apply_symm_apply k

private def mkBox12 (c0 c1 : Sum Bool (Fin 1))
    (h : ∀ i0 i1, c0 = Sum.inr i0 -> c1 = Sum.inr i1 -> False) : BoxHom 1 2 where
  coord := fun k => if k.val = 0 then c0 else c1
  mono := fun ⟨k1, hk1⟩ ⟨k2, hk2⟩ i1 i2 hlt h1 h2 => by
    dsimp only at hlt
    have hk10 : k1 = 0 := by omega
    have hk21 : k2 = 1 := by omega
    subst hk10; subst hk21
    dsimp only at h1 h2
    exact False.elim (h i1 i2 h1 h2)

private def box12ToFin8 (f : BoxHom 1 2) : Fin 8 :=
  match f.coord ⟨0, by decide⟩, f.coord ⟨1, by decide⟩ with
  | Sum.inl false, Sum.inl false => ⟨0, by decide⟩
  | Sum.inl false, Sum.inl true => ⟨1, by decide⟩
  | Sum.inl true, Sum.inl false => ⟨2, by decide⟩
  | Sum.inl true, Sum.inl true => ⟨3, by decide⟩
  | Sum.inl false, Sum.inr _ => ⟨4, by decide⟩
  | Sum.inl true, Sum.inr _ => ⟨5, by decide⟩
  | Sum.inr _, Sum.inl false => ⟨6, by decide⟩
  | Sum.inr _, Sum.inl true => ⟨7, by decide⟩
  | Sum.inr _, Sum.inr _ => ⟨0, by decide⟩

private def fin8ToBox12 (k : Fin 8) : BoxHom 1 2 :=
  match k.val with
  | 0 => mkBox12 (Sum.inl false) (Sum.inl false) (fun _ _ h _ => by cases h)
  | 1 => mkBox12 (Sum.inl false) (Sum.inl true) (fun _ _ h _ => by cases h)
  | 2 => mkBox12 (Sum.inl true) (Sum.inl false) (fun _ _ h _ => by cases h)
  | 3 => mkBox12 (Sum.inl true) (Sum.inl true) (fun _ _ h _ => by cases h)
  | 4 => mkBox12 (Sum.inl false) (Sum.inr ⟨0, by decide⟩) (fun _ _ h _ => by cases h)
  | 5 => mkBox12 (Sum.inl true) (Sum.inr ⟨0, by decide⟩) (fun _ _ h _ => by cases h)
  | 6 => mkBox12 (Sum.inr ⟨0, by decide⟩) (Sum.inl false) (fun _ _ _ h => by cases h)
  | _ => mkBox12 (Sum.inr ⟨0, by decide⟩) (Sum.inl true) (fun _ _ _ h => by cases h)

private def cube2Obj1EquivFin8 : (stdCube 2).obj 1 ≃ Fin 8 where
  toFun := box12ToFin8
  invFun := fin8ToBox12
  left_inv := fun f => by
    apply boxHom_ext
    intro k
    have hFin1 : ∀ i : Fin 1, i = ⟨0, by decide⟩ := fun ⟨v, hv⟩ => by
      apply Fin.ext; dsimp only; omega
    have hFin2 : ∀ x : Fin 2, x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := fun ⟨v, hv⟩ => by
      match v, hv with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr rfl
      | n + 2, hv => omega
    dsimp only [box12ToFin8, fin8ToBox12]
    cases h0 : f.coord ⟨0, by decide⟩ with
    | inl b0 =>
      cases h1 : f.coord ⟨1, by decide⟩ with
      | inl b1 =>
        cases b0 <;> cases b1 <;> rcases hFin2 k with rfl | rfl <;>
          first | exact h0.symm | exact h1.symm
      | inr i1 =>
        have hi1 := hFin1 i1; subst hi1
        cases b0 <;> rcases hFin2 k with rfl | rfl <;>
          first | exact h0.symm | exact h1.symm
    | inr i0 =>
      have hi0 := hFin1 i0; subst hi0
      cases h1 : f.coord ⟨1, by decide⟩ with
      | inl b1 =>
        cases b1 <;> rcases hFin2 k with rfl | rfl <;>
          first | exact h0.symm | exact h1.symm
      | inr i1 =>
        have hlt := f.mono ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ i1 (by decide) h0 h1
        have hi1 : i1.val = 0 := by omega
        omega
  right_inv := fun ⟨v, hv⟩ => by
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | n + 8, hv => omega

private theorem no_inj_fin_succ :
    ∀ (n : Nat) (f : Fin (n + 1) -> Fin n), (∀ a b, f a = f b -> a = b) -> False
  | 0, f, _ => Nat.not_lt_zero _ (f ⟨0, by decide⟩).isLt
  | n + 1, f, hInj => by
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    have hne_last : ∀ x : Fin (n + 1), (f ⟨x.val, by omega⟩).val ≠ (f last).val := fun x h => by
      have hEq := hInj ⟨x.val, by omega⟩ last (Fin.ext h)
      have hv : x.val = n + 1 := congrArg Fin.val hEq
      omega
    let f' : Fin (n + 1) -> Fin n := fun x =>
      let y := f ⟨x.val, by omega⟩
      let z := f last
      if hlt : y.val < z.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by have := hne_last x; omega⟩
    have hInj' : ∀ a b : Fin (n + 1), f' a = f' b -> a = b := by
      intro a b hab
      dsimp only [f'] at hab
      have hfa_v := hne_last a
      have hfb_v := hne_last b
      have hval := congrArg Fin.val hab
      split at hval <;> split at hval <;> dsimp only at hval
      · have hEq := hInj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.ext hval)
        have hv := congrArg Fin.val hEq
        exact Fin.ext hv
      · omega
      · omega
      · have hEq := hInj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.ext (by omega))
        have hv := congrArg Fin.val hEq
        exact Fin.ext hv
    exact no_inj_fin_succ n f' hInj'

private theorem cubical_prod_ne_cube2 :
    IsEmpty (CubicalIso (cubicalProd (stdCube 1) (stdCube 1)) (stdCube 2)) := by
  refine ⟨fun iso => ?_⟩
  let e1 : (cubicalProd (stdCube 1) (stdCube 1)).obj 1 ≃ (stdCube 2).obj 1 :=
    { toFun := iso.hom.app 1
      invFun := iso.inv.app 1
      left_inv := iso.hom_inv 1
      right_inv := iso.inv_hom 1 }
  let e : Fin 9 ≃ Fin 8 := (prodCube11EquivFin9.symm.trans e1).trans cube2Obj1EquivFin8
  exact no_inj_fin_succ 8 e.toFun (fun _ _ h => e.injective h)

/-! ## Part 5: Non-Degenerate Positive and Negative Model Category Witnesses -/

private theorem twoHom_subsingleton {a b : twoCat.Obj} (f g : twoCat.Hom a b) : f = g := by
  cases f; cases g
  exact congrArg PLift.up (Subsingleton.elim _ _)

private def twoInitial : HasInitial twoCat where
  obj := false
  isInitial :=
    { fromInit := fun _ => ⟨trivial⟩
      uniq := fun f => twoHom_subsingleton f _ }

private def twoTerminal : HasTerminal twoCat where
  obj := true
  isTerminal :=
    { toTerm := fun a => by cases a <;> exact ⟨trivial⟩
      uniq := fun f => twoHom_subsingleton f _ }

private def twoWFS_all_eq : WFS twoCat where
  L := fun _ => True
  R := fun {a b} _ => a = b
  left_char := fun _ =>
    ⟨fun _ _ _ g hg prob => by
        subst hg
        exact ⟨⟨prob.bot, twoHom_subsingleton _ _, twoHom_subsingleton _ _⟩⟩,
     fun _ => trivial⟩
  right_char := fun {x y} g =>
    ⟨fun hxy _ _ _ _ prob => by
        subst hxy
        exact ⟨⟨prob.bot, twoHom_subsingleton _ _, twoHom_subsingleton _ _⟩⟩,
     fun hRLP => by
        rcases hRLP g trivial ⟨twoCat.id x, twoCat.id y, twoHom_subsingleton _ _⟩ with ⟨sol⟩
        cases x <;> cases y
        · rfl
        · exact False.elim sol.diag.down
        · exact False.elim g.down
        · rfl⟩
  factor := fun {a b} f => ⟨b, f, twoCat.id b, trivial, rfl, twoHom_subsingleton _ _⟩

private def twoWFS_eq_all : WFS twoCat where
  L := fun {a b} _ => a = b
  R := fun _ => True
  left_char := fun {a b} f =>
    ⟨fun hab _ _ _ _ prob => by
        subst hab
        exact ⟨⟨prob.top, twoHom_subsingleton _ _, twoHom_subsingleton _ _⟩⟩,
     fun hLLP => by
        rcases hLLP f trivial ⟨twoCat.id a, twoCat.id b, twoHom_subsingleton _ _⟩ with ⟨sol⟩
        cases a <;> cases b
        · rfl
        · exact False.elim sol.diag.down
        · exact False.elim f.down
        · rfl⟩
  right_char := fun _ =>
    ⟨fun _ _ _ f hf prob => by
        subst hf
        exact ⟨⟨prob.top, twoHom_subsingleton _ _, twoHom_subsingleton _ _⟩⟩,
     fun _ => trivial⟩
  factor := fun {a b} f => ⟨a, twoCat.id a, f, rfl, trivial, twoHom_subsingleton _ _⟩

private def posModel : ModelCat twoCat where
  Cof := fun _ => True
  Fib := fun _ => True
  WE := fun {a b} _ => a = b
  init := twoInitial
  term := twoTerminal
  wfs_cof_tfib := twoWFS_all_eq
  wfs_tcof_fib := twoWFS_eq_all
  cof_eq := fun _ => Iff.rfl
  tfib_eq := fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  tcof_eq := fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  fib_eq := fun _ => Iff.rfl
  we_id := fun _ => rfl
  we_comp := fun _ _ hf hg => hf.trans hg
  we_left_cancel := fun _ _ hg hgf => hgf.trans hg.symm
  we_right_cancel := fun _ _ hf hgf => hf.symm.trans hgf

private def negVModel : ModelCat twoCat where
  Cof := fun _ => True
  Fib := fun {a b} _ => a = b
  WE := fun _ => True
  init := twoInitial
  term := twoTerminal
  wfs_cof_tfib := twoWFS_all_eq
  wfs_tcof_fib := twoWFS_all_eq
  cof_eq := fun _ => Iff.rfl
  tfib_eq := fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  tcof_eq := fun _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  fib_eq := fun _ => Iff.rfl
  we_id := fun _ => trivial
  we_comp := fun _ _ _ _ => trivial
  we_left_cancel := fun _ _ _ _ => trivial
  we_right_cancel := fun _ _ _ _ => trivial

private theorem two_hasPushouts : HasPushouts twoCat := by
  intro a b d f g
  refine ⟨⟨b || d, ?_, ?_, ?_⟩⟩
  · cases b <;> cases d <;> exact ⟨trivial⟩
  · cases b <;> cases d <;> exact ⟨trivial⟩
  · exact
      { comm := twoHom_subsingleton _ _
        desc := fun {z} u v _ => by
          cases b <;> cases d <;> cases z
          · exact ⟨trivial⟩
          · exact ⟨trivial⟩
          · exact False.elim v.down
          · exact ⟨trivial⟩
          · exact False.elim u.down
          · exact ⟨trivial⟩
          · exact False.elim u.down
          · exact ⟨trivial⟩
        desc_left := fun _ _ _ => twoHom_subsingleton _ _
        desc_right := fun _ _ _ => twoHom_subsingleton _ _
        uniq := fun _ _ _ _ _ _ => twoHom_subsingleton _ _ }

private theorem two_hasPullbacks : HasPullbacks twoCat := by
  intro a b d f g
  refine ⟨⟨a && b, ?_, ?_, ?_⟩⟩
  · cases a <;> cases b <;> exact ⟨trivial⟩
  · cases a <;> cases b <;> exact ⟨trivial⟩
  · exact
      { comm := twoHom_subsingleton _ _
        lift := fun {z} u v _ => by
          cases a <;> cases b <;> cases z
          · exact ⟨trivial⟩
          · exact False.elim u.down
          · exact ⟨trivial⟩
          · exact False.elim u.down
          · exact ⟨trivial⟩
          · exact False.elim v.down
          · exact ⟨trivial⟩
          · exact ⟨trivial⟩
        lift_left := fun _ _ _ => twoHom_subsingleton _ _
        lift_right := fun _ _ _ => twoHom_subsingleton _ _
        uniq := fun _ _ _ _ _ _ => twoHom_subsingleton _ _ }

private theorem twoCat_antisymm {x y : twoCat.Obj}
    (f : twoCat.Hom x y) (g : twoCat.Hom y x) : x = y := by
  cases x <;> cases y
  · rfl
  · exact False.elim g.down
  · exact False.elim f.down
  · rfl

private theorem posModel_m7_pp : SatisfiesM7_PushoutProd posModel posModel twoEnriched := by
  intro A B i K L j po _ _
  refine ⟨trivial, fun hor => ?_⟩
  change po.apex = twoEnriched.tensObj B L
  rcases hor with hAB | hKL
  · change A = B at hAB
    have hm' : twoCat.Hom (twoEnriched.tensObj B L) po.apex :=
      Eq.mp (congrArg (fun t => twoCat.Hom (twoEnriched.tensObj t L) po.apex) hAB) po.inl
    exact twoCat_antisymm (pushoutProdMap twoEnriched i j po) hm'
  · change K = L at hKL
    have hm' : twoCat.Hom (twoEnriched.tensObj B L) po.apex :=
      Eq.mp (congrArg (fun t => twoCat.Hom (twoEnriched.tensObj B t) po.apex) hKL) po.inr
    exact twoCat_antisymm (pushoutProdMap twoEnriched i j po) hm'

private theorem negVModel_not_m7_pp : ¬ SatisfiesM7_PushoutProd negVModel posModel twoEnriched := by
  intro hM7
  rcases two_hasPushouts (twoEnriched.tensMapR false twoStep)
    (twoEnriched.tensMapL twoStep false) with ⟨po⟩
  have hRes := (hM7 twoStep twoStep po trivial trivial).2 (Or.inr trivial)
  change po.apex = (true && true) at hRes
  have hle : twoCat.Hom po.apex false :=
    po.isPushout.desc (twoCat.id false) (twoCat.id false) (twoHom_subsingleton _ _)
  rw [hRes] at hle
  exact hle.down

private theorem negVModel_not_m7_ph : ¬ SatisfiesM7_PullbackHom negVModel posModel twoEnriched := by
  intro hM7
  rcases two_hasPullbacks (twoEnriched.homMapR false twoStep)
    (twoEnriched.homMapL twoStep true) with ⟨pb⟩
  have hRes := (hM7 twoStep twoStep pb trivial trivial).1
  change twoImp true false = pb.apex at hRes
  have hle : twoCat.Hom true pb.apex :=
    pb.isPullback.lift (twoCat.id true) (twoCat.id true) (twoHom_subsingleton _ _)
  rw [← hRes] at hle
  exact hle.down

theorem main_proof : type_of% @OMA.S_mo_243323.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V M E A B X Y i K L j p po pbH pbC
    exact ⟨llp_pushoutProd_iff_pullbackHom E i j p po pbH,
      llp_pushoutProd_iff_pullbackCot E i j p po pbC⟩
  · intro V M MV MM E hPO hPBV hPBM
    exact ⟨m7_pp_iff_ph MV MM E hPO hPBV, m7_pp_iff_pc MV MM E hPO hPBM⟩
  · intro V M MV MM E hM7
    exact homotopy_function_spaces MV MM E hM7
  · exact ⟨⟨prodCube11EquivFin9⟩, ⟨cube2Obj1EquivFin8⟩, cubical_prod_ne_cube2⟩
  · refine ⟨posModel, negVModel, ?_, posModel_m7_pp, ?_, ?_, trivial, trivial, trivial,
      negVModel_not_m7_pp, negVModel_not_m7_ph, ?_⟩
    · intro h; cases h
    · exact (m7_pp_iff_ph posModel posModel twoEnriched two_hasPushouts two_hasPullbacks).1
        posModel_m7_pp
    · exact (m7_pp_iff_pc posModel posModel twoEnriched two_hasPushouts two_hasPullbacks).1
        posModel_m7_pp
    · intro h; cases h

end OMA.P_mo_243323

theorem OMA.solution : type_of% @OMA.S_mo_243323.main :=
  OMA.P_mo_243323.main_proof
