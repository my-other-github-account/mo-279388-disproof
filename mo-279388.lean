import OMAStatements.S_mo_279388
/- MathOverflow 279388; Lean statement by @max-otc. Counterexample formalized by Hermes for my-other-github-account; Apache-2.0. -/
namespace Mo279388
open SimpleGraph
open HNNExtension
variable {G : Type} [Group G] {A B : Subgroup G}
private def flip (e : A ≃* B) : HNNExtension G A B e →* HNNExtension G B A e.symm :=
  lift of t⁻¹ (fun a => inv_t_mul_of (φ := e.symm) a)
@[simp] private theorem flipOf (e : A ≃* B) (g : G) : flip e (of g) = of g :=
  lift_of _ _ _ _
@[simp] private theorem flipT (e : A ≃* B) : flip e t = t⁻¹ := lift_t _ _ _
private theorem ff (e : A ≃* B) : (flip e.symm).comp (flip e) = MonoidHom.id _ := by
  apply hom_ext
  · ext x
    exact (congrArg (flip e.symm) (flipOf e x)).trans (flipOf e.symm x)
  · exact (congrArg (flip e.symm) (flipT e)).trans ((map_inv _ _).trans ((congrArg Inv.inv (flipT e.symm)).trans (inv_inv _)))
private def revEquiv (e : A ≃* B) : HNNExtension G A B e ≃* HNNExtension G B A e.symm :=
  MonoidHom.toMulEquiv (flip e) (flip e.symm) (ff e) (ff e.symm)
private theorem incompatible (e : A ≃* A) (x : A) (hx : e x ≠ e.symm x)
    (β : HNNExtension G A A e.symm ≃* HNNExtension G A A e.symm)
    (hb : ∀ g : G, β (of g) = revEquiv e (of g)) (ht : β t = revEquiv e t) : False := by
  have hbase (g : G) : β (of g) = of g := (hb g).trans (flipOf e g)
  have hletter : β t = t⁻¹ := ht.trans (flipT e)
  have h := congrArg β (equiv_eq_conj (φ := e.symm) x)
  simp only [map_mul, map_inv, hbase, hletter, inv_inv] at h
  rw [← equiv_symm_eq_conj (φ := e.symm)] at h
  exact hx (Subtype.ext (of_injective e.symm h.symm))
private theorem hull {H V : Type} [Group H] [Finite H] [MulAction H V] (T : SimpleGraph V)
    (hT : T.IsTree) (ha : ∀ h : H, ∀ v w : V, T.Adj v w → T.Adj (h • v) (h • w)) :
    ∃ s : Set V, s.Finite ∧ (∀ h : H, ∀ v ∈ s, h • v ∈ s) ∧ (T.induce s).IsTree := by
  classical
  let x := hT.connected.nonempty.some
  let p (g : H) : T.Walk x (g • x) := (hT.connected x (g • x)).some
  let f (g : H) : T →g T := ⟨(g • ·), fun {v w} => ha g v w⟩
  let q (h g : H) := (p g).map (f h)
  let s : Set V := ⋃ h : H, ⋃ g : H, {v | v ∈ (q h g).support}
  have mem (h g : H) (v) (hv : v ∈ (q h g).support) : v ∈ s :=
    Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨g,hv⟩⟩
  have orb (h : H) : h • x ∈ s := mem h 1 _ (q h 1).start_mem_support
  have hx : x ∈ s := by simpa using orb 1
  refine ⟨s, Set.finite_iUnion (fun h => Set.finite_iUnion (fun g => (q h g).support.finite_toSet)), ?_, ?_⟩
  · intro k v hv
    obtain ⟨h,g,hv⟩ : ∃ h g, v ∈ (q h g).support := by simpa [s] using hv
    simp only [q, Walk.support_map, List.mem_map] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    apply mem (k*h) g
    simp only [q, Walk.support_map, List.mem_map]
    exact ⟨u, hu, mul_smul k h u⟩
  · have reach (v : s) : (T.induce s).Reachable ⟨x,hx⟩ v := by
      obtain ⟨h,g,hv⟩ : ∃ h g, v.val ∈ (q h g).support := by exact Set.mem_iUnion.mp v.property |>.imp fun h hh => Set.mem_iUnion.mp hh
      have hp := (q 1 h).induce s (mem 1 h)
      have hp' : (T.induce s).Reachable ⟨x,hx⟩ ⟨h • x,orb h⟩ := by
        simpa [f] using hp.reachable
      apply hp'.trans
      exact (( (q h g).takeUntil v.val hv).induce s (fun z hz => mem h g z ((q h g).support_takeUntil_prefix_support hv |>.subset hz))).reachable
    have : Nonempty s := ⟨⟨x,hx⟩⟩
    exact ⟨⟨fun u v => (reach u).symm.trans (reach v)⟩, hT.isAcyclic.of_comap (Function.Embedding.subtype _)⟩

private theorem countFix {H V : Type} [Group H] [MulAction H V] [Fintype V]
    (hp : IsPGroup 7 H) (T : SimpleGraph V) (hT : T.IsTree)
    (ha : ∀ h : H, ∀ v w : V, T.Adj v w → T.Adj (h • v) (h • w)) : ∃ v : V, ∀ h : H, h • v = v := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : MulAction H T.Dart := {
    smul g d := ⟨⟨g • d.fst, g • d.snd⟩, ha g _ _ d.adj⟩
    one_smul d := Dart.ext _ _ (Prod.ext (one_smul _ _) (one_smul _ _))
    mul_smul g k d := Dart.ext _ _ (Prod.ext (mul_smul g k _) (mul_smul g k _)) }
  by_contra hn
  have : IsEmpty (MulAction.fixedPoints H V) := ⟨fun v => hn ⟨v.val,v.property⟩⟩
  have : IsEmpty (MulAction.fixedPoints H T.Dart) :=
    ⟨fun d => hn ⟨d.val.fst,fun g => congrArg (fun z : T.Dart => z.fst) (d.property g)⟩⟩
  have hv := hp.card_modEq_card_fixedPoints V
  have hd := hp.card_modEq_card_fixedPoints T.Dart
  simp only [Fintype.card_eq_zero, Nat.card_eq_fintype_card, Nat.ModEq, Nat.zero_mod] at hv hd
  rw [T.dart_card_eq_twice_card_edges] at hd
  have := hT.card_edgeFinset
  omega

private abbrev C := Multiplicative (ZMod 7)
private theorem baseFA (V : Type) (T : SimpleGraph V) [MulAction C V] (hT : T.IsTree)
    (ha : ∀ h : C, ∀ v w : V, T.Adj v w → T.Adj (h • v) (h • w)) : ∃ v : V, ∀ h : C, h • v = v := by
  classical
  obtain ⟨s,hs,hstab,ht⟩ := hull T hT ha
  let := hs.fintype
  let : MulAction C s := {
    smul h v := ⟨h • v.val, hstab h _ v.property⟩
    one_smul v := Subtype.ext (one_smul _ _)
    mul_smul h k v := Subtype.ext (mul_smul h k _) }
  have hp : IsPGroup 7 C := IsPGroup.of_card (n := 1) (by change Nat.card (ZMod 7) = _; simp)
  obtain ⟨v,hv⟩ := countFix hp _ ht (fun h v w => ha h v w)
  exact ⟨v.val, fun h => congrArg Subtype.val (hv h)⟩

private def dbl : C ≃* C where
  toFun a := Multiplicative.ofAdd (2 * a.toAdd)
  invFun a := Multiplicative.ofAdd (4 * a.toAdd)
  left_inv := by decide
  right_inv := by decide
  map_mul' a b := by change 2 * (a.toAdd + b.toAdd) = _ + _; apply mul_add
private def twist : (⊤ : Subgroup C) ≃* (⊤ : Subgroup C) :=
  (Subgroup.topEquiv.trans dbl).trans Subgroup.topEquiv.symm

private theorem refute : ¬ (type_of% @OMA.S_mo_279388.main) := by
  intro claim
  have faC : OMA.S_mo_279388.HasFA C := fun V T _ hT ha _ => baseFA V T hT ha
  obtain ⟨β,hb,ht⟩ := claim C faC Set.univ (by simp) ⊤ ⊤ ⊤ ⊤ twist twist.symm (revEquiv twist)
  exact incompatible twist ⟨Multiplicative.ofAdd 1, trivial⟩ (by decide) β (fun g => hb g trivial) ht
end Mo279388
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279388.main) := Mo279388.refute
