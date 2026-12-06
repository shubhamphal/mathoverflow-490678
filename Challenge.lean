module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

@[expose] public section
set_option maxSynthPendingDepth 3
namespace Mathoverflow490678
open CategoryTheory Limits MonoidalCategory
open scoped DirectSum TensorProduct
universe u
section
open Subsingleton (elim)
open Fin (elim0)
open Quot (ind)
open Module (Basis)
section
open Abelian Algebra.TensorProduct GradedMonoid DirectSum
variable (k F : Type u) [Field k] [CommRing F] [Algebra k F]
abbrev EnvelopingAlgebra : Type u := TensorProduct k F F
noncomputable def diagonalModule : ModuleCat.{u} (EnvelopingAlgebra k F) :=
 @ModuleCat.of (EnvelopingAlgebra k F) _ F _ (Module.compHom F (lmul' k (S := F)).toRingHom)
abbrev HH (n : ℕ) : Type u := Ext.{u} (diagonalModule k F) (diagonalModule k F) n
noncomputable instance instGOneHH : GOne (HH k F) := ⟨Ext.mk₀ (𝟙 _)⟩
noncomputable instance instGMulHH : GMul (HH k F) := ⟨fun a b => a.comp b rfl⟩
noncomputable instance instGRingHH : GRing (HH k F) where
  mul_zero a := a.comp_zero _ _ _ rfl; mul_add a b c := a.comp_add b c rfl
  zero_mul {i j} b := Ext.zero_comp (X := diagonalModule k F) (n := i) b (i + j) rfl
  add_mul a b c := Ext.add_comp a b c rfl; mul_one := fun ⟨_, a⟩ => congrArg _ a.comp_mk₀_id
  one_mul := fun ⟨i, a⟩ => (Eq.rec (motive := fun m h => mk _ ((Ext.mk₀ (𝟙 _)).comp a rfl) = mk m
    ((Ext.mk₀ (𝟙 _)).comp a h)) rfl (zero_add i)).trans (congrArg _ a.mk₀_id_comp)
  mul_assoc := fun ⟨i, a⟩ ⟨j, b⟩ ⟨l, c⟩ => (Eq.rec (motive := fun m h => mk _ ((a.comp b rfl).comp
    c rfl) = mk m ((a.comp b rfl).comp c h)) rfl (add_assoc i j l)).trans
    (congrArg _ (a.comp_assoc b c rfl rfl (add_assoc i j l)))
  natCast n := n • GOne.one; natCast_zero := zero_nsmul _; natCast_succ n := succ_nsmul _ n
  intCast z := z • GOne.one; intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n
noncomputable instance instModuleHH (n : ℕ) : Module F (HH k F n) :=
 Module.compHom (HH k F n) (includeLeftRingHom : F →+* EnvelopingAlgebra k F)
lemma gSm {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [GRing A] [∀ n, Module F (A n)]
  (h : ∀ (c : F) {i j} (a : A i) (b : A j), GMul.mul (c • a) b = c • GMul.mul a b ∧
   GMul.mul a (c • b) = c • GMul.mul a b) (c : F) (x y : ⨁ n, A n) :
  c • x * y = c • (x * y) ∧ x * c • y = c • (x * y) := by sorry
noncomputable instance instAlgebraHH : Algebra F (⨁ n : ℕ, HH k F n) :=
 let h := gSm F (A := HH k F) fun c _ _ a b =>
  ⟨a.smul_comp b rfl (includeLeftRingHom c), a.comp_smul b rfl (includeLeftRingHom c)⟩
 .ofModule (fun c x y => (h c x y).1) fun c x y => (h c x y).2
end
abbrev GenRatFunc (k : Type u) [Field k] (I : Type u) : Type u := FractionRing (MvPolynomial I k)
abbrev InfRatFunc (k : Type u) [Field k] : Type u := GenRatFunc k (ULift.{u} ℕ)
section
variable {α : Type u}
def tailTuple {n : ℕ} (m : Fin (n + 1) → α) : Fin n → α := fun i => m i.succ
def initTuple {n : ℕ} (m : Fin (n + 1) → α) : Fin n → α := fun i => m i.castSucc
def contractTuple [Mul α] {n : ℕ} (j : Fin n) (m : Fin (n + 1) → α) : Fin n → α :=
 fun i => if i.1 < j.1 then m i.castSucc else if i.1 = j.1 then m j.castSucc * m j.succ
  else m i.succ
end
section
open Function Fin LinearMap
variable (k F : Type u) [Field k] [CommRing F] [Algebra k F]
abbrev BarCochain (n : ℕ) : Type u := MultilinearMap k (fun _ : Fin n => F) F
variable {k F}
def hochschildCoboundaryApply {n : ℕ} (f : BarCochain k F n) (m : Fin (n + 1) → F) : F :=
 m 0 * f (tailTuple m) + (∑ j : Fin n, (-1 : ℤ) ^ (j.1 + 1) • f (contractTuple j m)) +
  (-1 : ℤ) ^ (n + 1) • (f (initTuple m) * m (Fin.last n))
lemma dLaw {n : ℕ} (f : BarCochain k F n) : let δ := hochschildCoboundaryApply (n := n)
    (∀ [DecidableEq (Fin (n + 1))] m l x,
      (∀ y, δ f (update m l (x + y)) = δ f (update m l x) + δ f (update m l y)) ∧
      ∀ c : k, δ f (update m l (c • x)) = c • δ f (update m l x)) ∧
    (∀ g m, δ (f + g) m = δ f m + δ g m) ∧ ∀ (c : F) m, δ (c • f) m = c • δ f m := by sorry
variable (k F)
def hochschildCoboundary (n : ℕ) : BarCochain k F n →ₗ[F] BarCochain k F (n + 1) :=
 ⟨⟨fun f => ⟨hochschildCoboundaryApply f, fun m l x => ((dLaw f).1 m l x).1,
   fun m l c x => ((dLaw f).1 m l x).2 c⟩,
  fun f g => MultilinearMap.ext ((dLaw f).2.1 g)⟩, fun c f => MultilinearMap.ext ((dLaw f).2.2 c)⟩
def barCocycles (n : ℕ) : Submodule F (BarCochain k F n) := ker (hochschildCoboundary k F n)
def barCoboundaries : ∀ n : ℕ, Submodule F (BarCochain k F n)
  | 0 => ⊥ | m + 1 => range (hochschildCoboundary k F m)
instance instAddCommGroupBarCocycles (n : ℕ) : AddCommGroup (barCocycles k F n) :=
 @Submodule.addCommGroup F (BarCochain k F n) _ MultilinearMap.instAddCommGroup _ _
abbrev BarHH (n : ℕ) : Type u :=
 barCocycles k F n ⧸ (barCoboundaries k F n).comap (barCocycles k F n).subtype
def barConst (c : F) : BarCochain k F 0 := .constOfIsEmpty k (fun _ : Fin 0 => F) c
def IsNormCochain (n : ℕ) (f : BarCochain k F n) : Prop :=
 ∀ (v : Fin n → F) (i : Fin n), v i = 1 → f v = 0
variable {k F}
def barCup {r s : ℕ} (f : BarCochain k F r) (g : BarCochain k F s) : BarCochain k F (r + s) :=
 ((⟨⟨fun u => u • g, fun _ _ => MultilinearMap.ext fun _ => add_mul ..⟩,
  fun _ _ => MultilinearMap.ext fun _ => smul_mul_assoc ..⟩ :
  F →ₗ[k] _).compMultilinearMap f).uncurrySum.domDomCongr finSumFinEquiv
theorem barConst_mem_cocycles (c : F) : barConst k F c ∈ barCocycles k F 0 := by sorry
def barHHMk {n : ℕ} (f : BarCochain k F n) (hf : f ∈ barCocycles k F n) : BarHH k F n :=
 Submodule.Quotient.mk ⟨f, hf⟩
end
section
open Finsupp Finset Function
section
variable {k ι : Type u} [CommRing k] {n : ℕ} (g : Fin n → (ι →₀ k))
noncomputable def piFinsupp : (Fin n → ι) →₀ k :=
 (Fintype.piFinset fun t => (g t).support).sum fun u => single u (∏ t, g t (u t))
end
variable {k F α : Type u} [Field k] [CommRing F] [Algebra k F]
variable {R : Type u} [CommRing R] [Algebra k R] {p : F →ₗ[k] α →₀ k} {n : ℕ}
end
theorem exists_normBasis (k F : Type u) [Field k] [CommRing F] [Nontrivial F]
  [Algebra k F] : ∃ (ι : Type u) (b : Basis (Option ι) k F), b none = 1 := by sorry
section
open Abelian Category Algebra.TensorProduct Finsupp Function Preadditive
open ModuleCat (ofHom hom_ext projective_of_free)
open Ext (mk₀ mk₀_bijective mk₀_comp_mk₀)
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F] (b : Basis ι k F)
open GradedMonoid Submodule DirectSum
open LinearMap (mem_ker)
theorem barCup_cocycle {r s : ℕ} {f : BarCochain k F r} {g : BarCochain k F s}
  (hf : f ∈ barCocycles k F r) (hg : g ∈ barCocycles k F s) :
  barCup f g ∈ barCocycles k F (r + s) := by sorry
lemma cpCb {r s : ℕ} {f : BarCochain k F r} {g : BarCochain k F s} :
    (f ∈ barCoboundaries k F r → g ∈ barCocycles k F s → barCup f g ∈ barCoboundaries k F _) ∧
    (f ∈ barCocycles k F r → g ∈ barCoboundaries k F s → barCup f g ∈ barCoboundaries k F _) :=
  by sorry
noncomputable def barHHCup {r s : ℕ} : BarHH k F r →ₗ[F] BarHH k F s →ₗ[F] BarHH k F (r + s) :=
 let qk {a c : barCocycles k F _} (h : ∀ m, a.1 m = c.1 m) :
  Submodule.Quotient.mk (p := (barCoboundaries k F _).comap _) a = Submodule.Quotient.mk c :=
  congrArg _ (Subtype.ext (MultilinearMap.ext h))
 let cp (f : barCocycles k F r) : BarHH k F s →ₗ[F] BarHH k F (r + s) :=
  liftQ _ ⟨⟨fun g => barHHMk (barCup f.1 g.1) (barCup_cocycle f.2 g.2),
   fun _ _ => qk fun _ => mul_add ..⟩, fun _ _ => qk fun _ => mul_left_comm ..⟩
   fun _ h => (Quotient.mk_eq_zero _).mpr (cpCb.2 f.2 h)
 liftQ _ ⟨⟨cp, fun _ _ => LinearMap.ext fun q => Quotient.induction_on _ q fun _ =>
   qk fun _ => add_mul ..⟩, fun _ _ => LinearMap.ext fun q => Quotient.induction_on _ q fun _ =>
   qk fun _ => mul_assoc ..⟩ fun _ h => LinearMap.ext fun q => Quotient.induction_on _ q fun g =>
   (Quotient.mk_eq_zero _).mpr (cpCb.1 h g.2)
variable (k F)
noncomputable instance instGOneBarHH : GOne (BarHH k F) :=
 ⟨barHHMk (barConst k F 1) (barConst_mem_cocycles 1)⟩
noncomputable instance instGMulBarHH : GMul (BarHH k F) := ⟨fun a b => barHHCup a b⟩
lemma hLaw : let M := GradedMonoid (BarHH k F)
    (∀ a : M, 1 * a = a) ∧ (∀ a : M, a * 1 = a) ∧ ∀ a c d : M, a * c * d = a * (c * d) := by sorry
noncomputable instance instGRingBarHH : GRing (BarHH k F) where
  mul_zero a := map_zero (barHHCup a); zero_mul c := congr($(map_zero barHHCup) c)
  mul_add a := map_add (barHHCup a); add_mul a c d := congr($(map_add barHHCup a c) d)
  one_mul := (hLaw k F).1; mul_one := (hLaw k F).2.1; mul_assoc := (hLaw k F).2.2
  natCast n := n • GOne.one; natCast_zero := zero_nsmul _; natCast_succ n := succ_nsmul _ n
  intCast z := z • GOne.one; intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n
noncomputable instance instAddCommGroupBarHH (n : ℕ) : AddCommGroup (BarHH k F n) :=
 Quotient.addCommGroup _
noncomputable instance instAlgebraBarHH : Algebra F (⨁ n : ℕ, BarHH k F n) :=
 let h := gSm F (A := BarHH k F) fun c _ _ a d =>
  ⟨congr($(map_smul barHHCup c a) d), map_smul (barHHCup a) c d⟩
 .ofModule (fun c x y => (h c x y).1) fun c x y => (h c x y).2
variable {k F}
variable (k F)
theorem hEqv :
    ∃ (e : ∀ n, HH k F n ≃ₗ[F] BarHH k F n) (E : (⨁ n, HH k F n) ≃ₐ[F] ⨁ n, BarHH k F n),
      ∀ n x, E (of (HH k F) n x) = of (BarHH k F) n (e n x) := by sorry
noncomputable def yonedaAlgebraEquivBarCohomology :
  (⨁ n : ℕ, HH k F n) ≃ₐ[F] (⨁ n : ℕ, BarHH k F n) := (hEqv k F).choose_spec.choose
noncomputable def yonedaLinearEquivBarHH (n : ℕ) : HH k F n ≃ₗ[F] BarHH k F n := (hEqv k F).choose n
theorem yonedaAlgebraEquivBarCohomology_of (n : ℕ) (x : HH k F n) :
  yonedaAlgebraEquivBarCohomology k F (of (HH k F) n x) =
   of (BarHH k F) n (yonedaLinearEquivBarHH k F n x) := by sorry
open Fin
theorem barHH_normalized_rep_and_exact :
    (∀ (n : ℕ) (f : BarCochain k F n), f ∈ barCocycles k F n →
      ∃ g : BarCochain k F n, g ∈ barCocycles k F n ∧ IsNormCochain k F n g ∧
        f - g ∈ barCoboundaries k F n) ∧
    (∀ (n : ℕ) (g : BarCochain k F n), IsNormCochain k F (n + 1) (hochschildCoboundary k F n g) →
      ∃ g' : BarCochain k F n, IsNormCochain k F n g' ∧
        hochschildCoboundary k F n g' = hochschildCoboundary k F n g) := by sorry
end
section
open Submodule Finsupp LinearMap
open List (ofFn ofFn_succ)
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F]
abbrev NormChain (_b : Basis (Option ι) k F) (n : ℕ) : Type u := (Fin n → ι) →₀ F
variable (b : Basis (Option ι) k F)
noncomputable def normProj : F →ₗ[k] (ι →₀ k) :=
 (lcomapDomain some (Option.some_injective _)).comp b.repr.toLinearMap
noncomputable def normChainGen (n : ℕ) (c : F) (v : Fin n → F) : NormChain b n :=
 c • (piFinsupp (fun t => normProj b (v t))).mapRange (algebraMap k F) (map_zero _)
noncomputable def normDiff (n : ℕ) : NormChain b (n + 1) →ₗ[F] NormChain b n :=
 linearCombination F fun u => single (tailTuple u) (b (some (u 0))) + (∑ j : Fin n,
  (-1 : ℤ) ^ (j.1 + 1) • normChainGen b n 1 (contractTuple j fun t => b (some (u t)))) +
  (-1 : ℤ) ^ (n + 1) • single (initTuple u) (b (some (u (Fin.last n))))
noncomputable def normPair (n : ℕ) (f : BarCochain k F n) : Module.Dual F (NormChain b n) :=
 linearCombination F fun u => f fun t => b (some (u t))
noncomputable def normCycles : (n : ℕ) → Submodule F (NormChain b n)
  | 0 => ⊤ | n + 1 => ker (normDiff b n)
noncomputable def normBoundaries (n : ℕ) : Submodule F (normCycles b n) :=
 (range (normDiff b n)).comap (normCycles b n).subtype
noncomputable instance instAddCommGroupNormCycles (n : ℕ) : AddCommGroup (normCycles b n) :=
 @Submodule.addCommGroup F (NormChain b n) _ Finsupp.instAddCommGroup _ _
noncomputable abbrev NormHH (n : ℕ) : Type u := normCycles b n ⧸ normBoundaries b n
lemma nLaw (hb : b none = 1) (n : ℕ) :
    let nr := (barHH_normalized_rep_and_exact k F).1 n
    let μ (f : barCocycles k F n) :=
      (normPair b n (nr f.1 f.2).choose).comp (normCycles b n).subtype
    (∀ f, normBoundaries b n ≤ ker (μ f)) ∧ (∀ a c, μ (a + c) = μ a + μ c) ∧
    (∀ (r : F) f, μ (r • f) = r • μ f) ∧ ∀ f, f.1 ∈ barCoboundaries k F n → μ f = 0 := by sorry
noncomputable def barHHToDualNormHH (hb : b none = 1) (n : ℕ) :
  BarHH k F n →ₗ[F] Module.Dual F (NormHH b n) :=
 let L := nLaw b hb n
 liftQ _ ⟨⟨fun f => liftQ _ ((normPair b n
  ((barHH_normalized_rep_and_exact k F).1 n f.1 f.2).choose).comp (normCycles b n).subtype)
  (L.1 f), fun a c => ext <| ind fun z => congr($(L.2.1 a c) z)⟩,
  fun r f => ext <| ind fun z => congr($(L.2.2.1 r f) z)⟩
  fun f h => ext <| ind fun z => congr($(L.2.2.2 f h) z)
def barCupPow {d : ℕ} (f : BarCochain k F d) : (m : ℕ) → BarCochain k F (d * m)
  | 0 => barConst k F 1
  | m + 1 => (barCup f (barCupPow f m)).domDomCongr
      (finCongr ((add_comm d _).trans (Nat.mul_succ d m).symm))
def IsSymmetricTwoCochain (β : BarCochain k F 2) : Prop := ∀ x y : F, β ![x, y] = β ![y, x]
noncomputable def normChainCast {m n : ℕ} (h : m = n) : NormChain b m ≃ₗ[F] NormChain b n :=
 Finsupp.domLCongr (.arrowCongr (finCongr h) (.refl ι))
noncomputable def normCons (n : ℕ) (a : ι) : NormChain b n →ₗ[F] NormChain b (n + 1) :=
 linearCombination F fun u => single (@Fin.cons n (fun _ => ι) a u) 1
noncomputable def normShuf : (r s : ℕ) → NormChain b r →ₗ[F] NormChain b s →ₗ[F] NormChain b (r + s)
  | 0, s => linearCombination F fun _ => (normChainCast b (zero_add s).symm).toLinearMap
  | _ + 1, 0 => .flip (linearCombination F fun _ => .id)
  | r + 1, s + 1 => linearCombination F fun u => linearCombination F fun w =>
      normChainCast b (Nat.add_right_comm r 1 (s + 1)).symm (normCons b (r + s + 1) (u 0)
        (normShuf r (s + 1) (single (tailTuple u) 1) (single w 1)) + (-1 : ℤ) ^ (r + 1) •
        normCons b (r + s + 1) (w 0) (normChainCast b (Nat.add_right_comm r 1 s)
          (normShuf (r + 1) s (single u 1) (single (tailTuple w) 1))))
  termination_by r s => r + s
noncomputable def normDiffExt : (r : ℕ) → NormChain b r →ₗ[F] NormChain b (r - 1)
  | 0 | 1 => 0 | n + 2 => normDiff b (n + 1)
theorem normShuf_comm (r s : ℕ) (x : NormChain b r) (y : NormChain b s) :
  normChainCast b (add_comm s r) (normShuf b s r y x) =
   (-1 : ℤ) ^ (r * s) • normShuf b r s x y := by sorry
theorem normShuf_assoc (r s t : ℕ) (x : NormChain b r) (y : NormChain b s) (z : NormChain b t) :
  normChainCast b (add_assoc r s t) (normShuf b (r + s) t (normShuf b r s x y) z) =
   normShuf b r (s + t) x (normShuf b s t y z) := by sorry
theorem normDiff_normShuf (hb : b none = 1) (r s : ℕ) (x : NormChain b r) (y : NormChain b s)
  (hrs : 0 < r + s) :
  normDiff b (r + s - 1) (normChainCast b (Nat.sub_add_cancel hrs).symm (normShuf b r s x y)) =
   (if hr : 0 < r then normChainCast b (Nat.sub_add_comm (Nat.succ_le_of_lt hr)).symm
    (normShuf b (r - 1) s (normDiffExt b r x) y) else 0) +
   (-1 : ℤ) ^ r • (if hs : 0 < s then normChainCast b
    (Nat.add_sub_assoc (Nat.succ_le_of_lt hs) r).symm
    (normShuf b r (s - 1) x (normDiffExt b s y)) else 0) := by sorry
noncomputable def singleDivPow (u v : ι) : (m : ℕ) → NormChain b (2 * m)
  | 0 => single elim0 1
  | m + 1 => normCons b (2 * m + 1) u (normCons b (2 * m) v (singleDivPow u v m))
noncomputable def normDivPowList (z : NormChain b 2) :
    List (Fin 2 → ι) → ∀ m : ℕ, NormChain b (2 * m)
  | [], 0 => single elim0 1 | [], _ + 1 => 0
  | w :: L, m => ∑ a : Fin (m + 1), (z w) ^ a.1 • normChainCast b
      ((Nat.mul_add 2 a.1 (m - a.1)).symm.trans
        (congrArg (2 * ·) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2))))
      (normShuf b (2 * a.1) (2 * (m - a.1))
        (singleDivPow b (w 0) (w 1) a.1) (normDivPowList z L (m - a.1)))
noncomputable def normDivPow (z : NormChain b 2) (m : ℕ) : NormChain b (2 * m) :=
 let _ : LinearOrder (Fin 2 → ι) :=
  @linearOrderOfSTO _ (WellOrderingRel (α := Fin 2 → ι)) _ (Classical.decRel _)
 normDivPowList b z (z.support.sort (· ≤ ·)) m
theorem symmetric_cocycle_dividedPower_pairing {β : BarCochain k F 2}
    (hβ : IsSymmetricTwoCochain β) (z : NormChain b 2) (m : ℕ) :
    normPair b (2 * m) (barCupPow β m) (normDivPow b z m) = (normPair b 2 β z) ^ m := by sorry
end
section
open Submodule Finsupp LinearMap DirectSum
variable {k F ι : Type u} [Field k] [Field F] [Algebra k F] (b : Basis (Option ι) k F)
lemma nBij (hb : b none = 1) (n : ℕ) : Function.Bijective (barHHToDualNormHH b hb n) := by sorry
noncomputable def barHHEquivDualNormHH (hb : b none = 1) (n : ℕ) :
  BarHH k F n ≃ₗ[F] Module.Dual F (NormHH b n) :=
 .ofBijective (barHHToDualNormHH b hb n) (nBij b hb n)
theorem symmetric_cocycle_not_isNilpotent (hb : b none = 1) {β : BarCochain k F 2}
    (hβc : β ∈ barCocycles k F 2) (hβn : IsNormCochain k F 2 β) (hβs : IsSymmetricTwoCochain β)
    {z : NormChain b 2} (hz : normDiff b 1 z = 0) (hpair : normPair b 2 β z ≠ 0) :
    ¬ IsNilpotent (of (BarHH k F) 2 (barHHMk β hβc)) ∧
    ¬ IsNilpotent ((yonedaAlgebraEquivBarCohomology k F).symm
      (of (BarHH k F) 2 (barHHMk β hβc))) := by sorry
end
end
section
open Finset Equiv Equiv.Perm Function DirectSum GradedMonoid Algebra Submodule
open Subsingleton (elim)
open Module (Basis Dual)
open Finsupp (support_mono single_apply)
open Fintype (piFinset mem_piFinset card_coe card_prod)
open scoped symmDiff
def IsShuffle (r s : ℕ) (σ : Perm (Fin (r + s))) : Prop :=
 StrictMono (fun i : Fin r => σ (.castAdd s i)) ∧ StrictMono (fun j : Fin s => σ (.natAdd r j))
instance instDecidableIsShuffle (r s : ℕ) (σ : Perm (Fin (r + s))) : Decidable (IsShuffle r s σ) :=
 inferInstanceAs (Decidable ((∀ a b, a < b → σ _ < σ _) ∧ ∀ a b, a < b → σ _ < σ _))
def shuffleFinset (r s : ℕ) : Finset (Perm (Fin (r + s))) := univ.filter (IsShuffle r s)
abbrev AltForm (F V : Type u) [CommRing F] [AddCommGroup V] [Module F V] (n : ℕ) : Type u :=
 AlternatingMap F V F (Fin n)
section
variable {F V : Type u} [CommRing F] [AddCommGroup V] [Module F V] {r s : ℕ}
def wA (p : AltForm F V r) (q : AltForm F V s) (v : Fin (r + s) → V) : F :=
 ∑ w ∈ shuffleFinset r s, (sign w : ℤ) • (p (v ∘ w ∘ .castAdd s) * q (v ∘ w ∘ .natAdd r))
lemma wx (p : AltForm F V r) (q : AltForm F V s) : (∃ M : MultilinearMap F (fun _ : Fin (r + s) =>
 V) F, wA p q = M) ∧ ∀ v a b, v a = v b → a ≠ b → wA p q v = 0 := by sorry
def shuffleWedge (α : AltForm F V r) (β : AltForm F V s) : AltForm F V (r + s) := ⟨⟨wA α β, fun {_}
 => (wx α β).1.elim fun M e => e ▸ M.map_update_add, fun {_} => (wx α β).1.elim fun M e => e ▸
 M.map_update_smul⟩, (wx α β).2⟩
end
def altConst (F V : Type u) [CommRing F] [AddCommGroup V] [Module F V] (c : F) : AltForm F V 0 :=
 .constOfIsEmpty F V (Fin 0) c
def finsetInvCount {I : Type u} [LinearOrder I] (A B : Finset I) : ℕ :=
 ((A ×ˢ B).filter fun q => q.2 < q.1).card
abbrev wB {A : ℕ → Type u} := @GradedMonoid.mk ℕ A
def GAl {F : Type u} (A : ℕ → Type u) [∀ n, Add (A n)] [∀ n, SMul F (A n)] (u : F → A 0) (m : ∀ {i
 j}, A i → A j → A (i + j)) := (∀ {i j} a (b c : A j), m (i := i) a (b + c) = m a b + m a c) ∧ (∀ {i
 j} (a b : A i) c, m (j := j) (a + b) c = m a c + m b c) ∧ (∀ r (x : GradedMonoid A), wB _ (m (u r)
 x.2) = wB x.1 (r • x.2)) ∧ (∀ r (x : GradedMonoid A), wB _ (m x.2 (u r)) = wB x.1 (r • x.2)) ∧ ∀ a
 b c : GradedMonoid A, wB _ (m (m a.2 b.2) c.2) = wB _ (m a.2 (m b.2 c.2))
lemma z0 {G H : Type u} [AddGroup G] [AddGroup H] (f : G → H) (h : ∀ x y, f (x + y) = f x + f y) :
 f 0 = 0 := by sorry
section
variable {F : Type u} [CommRing F] {A B : ℕ → Type u} [∀ n, AddCommGroup (A n)]
 [∀ n, Module F (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module F (B n)]
lemma lo (f : ∀ n, A n →ₗ[F] B n) {n} (a : A n) : lmap f (of A n a) = of B n (f n a) := by sorry
abbrev mR [o : GOne A] [g : GMul A] {u : F → A 0} (h : GAl A u g.mul) (e : u 1 = o.one) :
 GRing A where
 mul_zero a := z0 _ (h.1 a); zero_mul b := z0 (g.mul · b) (h.2.1 · · b); mul_add := h.1
 add_mul := h.2.1; mul_assoc := h.2.2.2.2
 one_mul x := (e ▸ h.2.2.1 1 x).trans (congrArg (wB x.1) (one_smul F x.2))
 mul_one x := (e ▸ h.2.2.2.1 1 x).trans (congrArg (wB x.1) (one_smul F x.2))
 natCast n := n • o.one; natCast_zero := zero_nsmul _; natCast_succ := succ_nsmul _
 intCast z := z • o.one; intCast_ofNat := natCast_zsmul _; intCast_negSucc_ofNat := negSucc_zsmul _
variable [GSemiring A] [GSemiring B]
abbrev wD (u : F →ₗ[F] A 0) (h : GAl A u GMul.mul) (e : u 1 = GOne.one) : GAlgebra F A := ⟨u.1, e,
 fun r s => (congrArg (wB 0) (u.map_smul r s)).trans (h.2.2.1 r ⟨0, u s⟩).symm, fun r x => (h.2.2.1
 r x).trans (h.2.2.2.1 r x).symm, fun r x => (h.2.2.1 r x).symm⟩
lemma dm {u : F → A 0} (h : GAl A u GMul.mul) (c : F) (x y : ⨁ n, A n) :
 (c • x) * y = c • (x * y) ∧ x * (c • y) = c • (x * y) := by sorry
lemma dl (f : ∀ n, A n →ₗ[F] B n) (m : ∀ {r s} a b, f (r + s) (GMul.mul a b) =
 GMul.mul (f r a) (f s b)) (x y) : lmap f (x * y) = lmap f x * lmap f y := by sorry
noncomputable def dE [Algebra F (⨁ n, A n)] [Algebra F (⨁ n, B n)] (e : ∀ n, A n ≃ₗ[F] B n) (m : ∀
 {r s} a b, e (r + s) (GMul.mul a b) = GMul.mul (e r a) (e s b)) (c : ∀ r, lmap (fun n =>
 (e n).1) (algebraMap F _ r) = algebraMap F _ r) : (⨁ n, A n) ≃ₐ[F] (⨁ n, B n) := ⟨⟨lmap fun n =>
 (e n).1, lmap fun n => (e n).symm.1, fun x => DFinsupp.ext fun n => (e n).symm_apply_apply (x n),
 fun x => DFinsupp.ext fun n => (e n).apply_symm_apply (x n)⟩, dl _ m, map_add _, c⟩
end
abbrev ExtPolyIdx (J I₁ : Type u) (n : ℕ) : Type u :=
 {p : Finset J × (I₁ →₀ ℕ) // #p.1 + 2 * (p.2.sum fun _ m => m) = n}
section
variable {I₁ : Type u}
noncomputable def finsuppSubFinset (μ : I₁ →₀ ℕ) : Finset (I₁ →₀ ℕ) :=
 let d := Classical.decEq I₁; @image _ _ (Classical.decEq _) (fun f : μ.support → ℕ => μ.support.sum
  fun r => @dite _ (r ∈ μ.support) (@decidableMem _ d _ _) (fun h => .single r (f ⟨r, h⟩)) fun _ =>
  0) (@piFinset _ (Classical.decEq _) _ _ fun r => range (μ r.1 + 1))
end
abbrev ExtPolyTerm (F J I₁ : Type u) (n : ℕ) : Type u := ExtPolyIdx J I₁ n → F
lemma extPolyMul_snd_deg {J I₁ : Type u} [DecidableEq J] {n₁ n₂ : ℕ} (q : ExtPolyIdx J I₁ (n₁ + n₂))
 (A : q.1.1.powerset) (ν : finsuppSubFinset q.1.2) (h : #A.1 + 2 * (ν.1.sum fun _ m => m) = n₁) :
 (q.1.1 \ A.1).card + 2 * ((q.1.2 - ν.1).sum fun _ m => m) = n₂ := by sorry
noncomputable def extPolyMul {F J I₁ : Type u} [CommRing F] [LinearOrder J] {n₁ n₂ : ℕ} (f :
 ExtPolyTerm F J I₁ n₁) (g : ExtPolyTerm F J I₁ n₂) : ExtPolyTerm F J I₁ (n₁ + n₂) := fun q => ∑ A :
 q.1.1.powerset, ∑ ν : finsuppSubFinset q.1.2, if h : #A.1 + 2 * (ν.1.sum fun _ m => m) = n₁ then
 (-1 : ℤ) ^ finsetInvCount A.1 (q.1.1 \ A.1) • (f ⟨(A.1, ν.1), h⟩ * g ⟨(q.1.1 \ A.1, q.1.2 - ν.1),
 extPolyMul_snd_deg q A ν h⟩) else 0
section
open MvPolynomial
variable {F J K : Type u} [CommRing F]
lemma epx [LinearOrder J] : GAl (ExtPolyTerm F J K) (fun c _ => c) extPolyMul := by sorry
end
section
variable (F J I₁ : Type u) [CommRing F]
abbrev CompletedExtPolySeries : Type u := ⨁ n : ℕ, ExtPolyTerm F J I₁ n
noncomputable instance instGOneExtPoly : GOne (ExtPolyTerm F J I₁) := ⟨fun _ => 1⟩
variable [LinearOrder J]
noncomputable instance instGMulExtPoly : GMul (ExtPolyTerm F J I₁) := ⟨extPolyMul⟩
noncomputable instance instGRingExtPoly : GRing (ExtPolyTerm F J I₁) := mR epx rfl
noncomputable instance instGSemiringExtPoly : GSemiring (ExtPolyTerm F J I₁) := inferInstance
noncomputable instance instGNonUnitalNonAssocSemiringExtPoly :
 GNonUnitalNonAssocSemiring (ExtPolyTerm F J I₁) := inferInstance
noncomputable instance instGAlgebraExtPoly : GAlgebra F (ExtPolyTerm F J I₁) :=
 wD ⟨⟨fun c _ => c, fun _ _ => rfl⟩, fun _ _ => rfl⟩ epx rfl
end
abbrev ExteriorSeriesTerm (F I : Type u) [CommRing F] [LinearOrder I] (n : ℕ) : Type u :=
 {S : Finset I // #S = n} → F
lemma jS {I : Type u} [DecidableEq I] {r s} (S : {S : Finset I // #S = r + s})
 (A : S.1.powersetCard r) : #(S.1 \ A.1) = s := by sorry
lemma i2 {I K : Type u} [IsEmpty K] {n} (q : ExtPolyIdx I K n) : #q.1.1 = n := by sorry
section
variable {F I : Type u} [CommRing F] [LinearOrder I]
def extSeriesMul {r s : ℕ} (f : ExteriorSeriesTerm F I r) (g : ExteriorSeriesTerm F I s) :
 ExteriorSeriesTerm F I (r + s) := fun S => ∑ A : S.1.powersetCard r, (-1 : ℤ) ^ finsetInvCount A.1
 (S.1 \ A.1) • (f ⟨A.1, (mem_powersetCard.mp A.2).2⟩ * g ⟨S.1 \ A.1, jS S A⟩)
lemma im {K : Type u} {r s} (f : ExtPolyTerm F I K r) (g : ExtPolyTerm F I K s) :
 (fun S : {S : Finset I // #S = r + s} => extPolyMul f g ⟨(S.1, 0), S.2⟩) =
  extSeriesMul (fun S => f ⟨(S.1, 0), S.2⟩) fun S => g ⟨(S.1, 0), S.2⟩ := by sorry
lemma esx : GAl (ExteriorSeriesTerm F I) (fun r _ => r) extSeriesMul := by sorry
variable (F I)
instance instGOneExtSeries : GOne (ExteriorSeriesTerm F I) := ⟨fun _ => 1⟩
instance instGMulExtSeries : GMul (ExteriorSeriesTerm F I) := ⟨extSeriesMul⟩
instance instGRingExtSeries : GRing (ExteriorSeriesTerm F I) := mR esx rfl
abbrev CompletedExteriorSeries : Type u := ⨁ n : ℕ, ExteriorSeriesTerm F I n
instance instAlgebraExtSeries : Algebra F (CompletedExteriorSeries F I) :=
 .ofModule (fun c x y => (dm esx c x y).1) fun c x y => (dm esx c x y).2
end
noncomputable def extPolyEquivExtSeriesOfIsEmpty (F J I₁ : Type u) [CommRing F] [LinearOrder J] [hI
 : IsEmpty I₁] : CompletedExtPolySeries F J I₁ ≃ₐ[F] CompletedExteriorSeries F J := dE (fun _ =>
 ⟨⟨⟨fun f S => f ⟨(S.1, 0), S.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun g q => g ⟨q.1.1, i2 q⟩, fun
 f => funext fun _ => congrArg f (Subtype.ext (Prod.ext rfl (Finsupp.ext hI.elim))), fun _ =>
 rfl⟩) im fun r => (congrArg _ (algebraMap_eq_smul_one r)).trans ((map_smul _ r 1).trans
 (congrArg _ (lo _ _)))
section
variable {F V I : Type u} [CommRing F] [AddCommGroup V] [Module F V] [LinearOrder I]
 (b : Basis I F V)
noncomputable def altFormToSeries (n : ℕ) : AltForm F V n →ₗ[F] ExteriorSeriesTerm F I n :=
 ⟨⟨fun f S => f (b ∘ S.1.orderEmbOfFin S.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem altFormToSeries_bijective (n : ℕ) : Bijective (altFormToSeries b n) := by sorry
lemma aW {r s} (x : AltForm F V r) (y : AltForm F V s) :
 altFormToSeries b (r + s) (shuffleWedge x y) =
  extSeriesMul (altFormToSeries b r x) (altFormToSeries b s y) := by sorry
end
section
variable {F V I : Type u} [CommRing F] [AddCommGroup V] [Module F V]
lemma afx : GAl (AltForm F V) (altConst F V) shuffleWedge := by sorry
section
variable (F V)
instance instGOneAltForm : GOne (AltForm F V) := ⟨altConst F V 1⟩
instance instGMulAltForm : GMul (AltForm F V) := ⟨shuffleWedge⟩
instance instGRingAltForm : GRing (AltForm F V) := mR afx rfl
instance instAddCommGroupAltForm (n : ℕ) : AddCommGroup (AltForm F V n) :=
 AlternatingMap.instAddCommGroup
abbrev AltAlgebra : Type u := ⨁ n : ℕ, AltForm F V n
instance instAlgebraAltForm : Algebra F (AltAlgebra F V) :=
 .ofModule (fun c x y => (dm afx c x y).1) fun c x y => (dm afx c x y).2
end
noncomputable def altAlgebraEquivSeries [LinearOrder I] (b : Basis I F V) :
 AltAlgebra F V ≃ₐ[F] CompletedExteriorSeries F I :=
 dE (fun n => .ofBijective (altFormToSeries b n) (altFormToSeries_bijective b n)) (aW b) fun r =>
  (map_smul _ r 1).trans (congrArg _ (lo _ _))
theorem altAlgebra_of_mul_of_comm {r s : ℕ} (α : AltForm F V r) (β : AltForm F V s) : of (AltForm F
 V) s β * of (AltForm F V) r α = (-1 : ℤ) ^ (r * s) • (of (AltForm F V) r α * of (AltForm F V) s β)
    := by sorry
theorem altAlgebra_odd_sq_zero {n : ℕ} (hn : Odd n) (α : AltForm F V n) :
 (of (AltForm F V) n α) ^ 2 = 0 := by sorry
section
variable (p : ℕ) [hp : Fact p.Prime] [CharP F p]
theorem altAlgebra_even_pow_prime_zero {n : ℕ} (hn : Even n) (hpos : 0 < n) (α : AltForm F V n) :
 of (AltForm F V) n α ^ p = 0 := by sorry
end
theorem altAlgebra_pos_isNilpotent_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP F p]
 (x : AltAlgebra F V) (hx : x 0 = 0) : IsNilpotent x := by sorry
theorem altAlgebra_charTwo_pos_sq_zero [CharP F 2] (x : AltAlgebra F V) (hx : x 0 = 0) :
 x ^ 2 = 0 := by sorry
end
instance instLinearOrderULiftNat : LinearOrder (ULift.{u} ℕ) :=
 LinearOrder.lift' ULift.down ULift.down_injective
section
variable (F : Type u) [CommRing F]
noncomputable def symplecticDivPowSeries (m : ℕ) : ExteriorSeriesTerm F (ULift.{u} ℕ) (2 * m) := fun
 S => if ∀ x ∈ S.1, (⟨if Even x.down then x.down + 1 else x.down - 1⟩ : ULift.{u} ℕ) ∈ S.1 then 1
 else 0
noncomputable def symplecticSeries : CompletedExteriorSeries F (ULift.{u} ℕ) :=
 of (ExteriorSeriesTerm F (ULift.{u} ℕ)) 2 (symplecticDivPowSeries F 1)
theorem symplecticSeries_pow (m : ℕ) : (symplecticSeries F) ^ m = (m.factorial : F) •
 of (ExteriorSeriesTerm F (ULift.{u} ℕ)) (2 * m) (symplecticDivPowSeries F m) := by sorry
variable [Nontrivial F]
theorem symplecticDivPowSeries_ne_zero (m : ℕ) : symplecticDivPowSeries F m ≠ 0 := by sorry
theorem extSeries_unbounded_products (N : ℕ) : ∃ f : Fin N → CompletedExteriorSeries F (ULift.{u}
 ℕ), (∀ i : Fin N, f i 0 = 0) ∧ (List.ofFn f).prod ≠ 0 := by sorry
end
section
variable (F : Type u) [Field F]
theorem symplecticSeries_not_isNilpotent [CharZero F] : ¬ IsNilpotent (symplecticSeries F) :=
  by sorry
theorem symplecticSeries_pow_pred_prime_ne_zero (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
 (symplecticSeries F) ^ (p - 1) ≠ 0 := by sorry
end
def altOfDual {F V : Type u} [CommRing F] [AddCommGroup V] [Module F V] (φ : Dual F V) :
 AltForm F V 1 := .ofSubsingleton F V F (0 : Fin 1) φ
noncomputable def exteriorDualToAlt (F V : Type u) [CommRing F] [AddCommGroup V] [Module F V] :
 ExteriorAlgebra F (Dual F V) →ₐ[F] AltAlgebra F V := ExteriorAlgebra.lift F ⟨lof F ℕ (AltForm F V)
 1 ∘ₗ ⟨⟨altOfDual, fun _ _ => AlternatingMap.ext fun _ => rfl⟩, fun _ _ => AlternatingMap.ext fun _
 => rfl⟩, fun _ => (sq _).symm.trans (altAlgebra_odd_sq_zero odd_one _)⟩
section
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
variable (F V) in
theorem exteriorDualToAlt_injective : Injective (exteriorDualToAlt F V) := by sorry
theorem exteriorDualToAlt_bijective_and_generation : (Bijective (exteriorDualToAlt F V) ↔
 Module.Finite F V) ∧ (adjoin F {z : AltAlgebra F V | ∃ α, z = of (AltForm F V) 1 α} = ⊤ ↔
 Module.Finite F V) ∧ ((∃ N : ℕ, adjoin F {z : AltAlgebra F V | ∃ d ≤ N, ∃ α, z = of (AltForm F V) d
 α} = ⊤) ↔ Module.Finite F V) := by sorry
end
section
open KaehlerDifferential (D span_range_derivation)
variable (k F : Type u) [Field k] [CommRing F] [Algebra k F]
structure AltMultiderivation (n : ℕ) extends AlternatingMap k F F (Fin n) where
 map_update_mul' : ∀ (m : Fin n → F) (l : Fin n) (a b : F), toFun (update m l (a * b)) =
  a * toFun (update m l b) + b * toFun (update m l a)
lemma km {n} (f : AltForm F (Ω[F⁄k]) n) (m : Fin n → F) (l) (a b : F) :
 f (D k F ∘ update m l (a * b)) = a * f (D k F ∘ update m l b) + b * f (D k F ∘ update m l a) :=
  by sorry
noncomputable def altFormKaehlerToMultideriv (n : ℕ) (α : AltForm F (Ω[F⁄k]) n) : AltMultiderivation
 k F n := ⟨⟨(α.1.restrictScalars k).compLinearMap fun _ => (D k F).toLinearMap, fun _ _ _ h =>
 α.map_eq_zero_of_eq _ (congrArg (D k F) h)⟩, km k F α⟩
theorem altFormKaehlerToMultideriv_bijective (n : ℕ) :
 Bijective (altFormKaehlerToMultideriv k F n) := by sorry
end
section
open MvPolynomial
variable {F J I₁ : Type u} [CommRing F]
noncomputable def cliffordActive [DecidableEq J] (c : I₁ → J →₀ F) (τ : I₁ →₀ ℕ) : Finset J :=
 τ.support.biUnion fun r => (c r).support
noncomputable def cliffordWeight [DecidableEq J] [DecidableEq I₁] (c : I₁ → J →₀ F) (B : Finset J)
 (τ : I₁ →₀ ℕ) : F := ((piFinset fun _ : B => τ.support).filter fun π =>
  ∀ r ∈ τ.support, #(univ.filter fun j : B => π j = r) = τ r).sum fun π => ∏ j : B, c (π j) j.1
structure CliffordExtPolyTerm (F J I₁ : Type u) [CommRing F] (c : I₁ → J →₀ F) (n : ℕ) : Type u
 where
 /-- Vl. -/
 coeff : ExtPolyTerm F J I₁ n
noncomputable def cliffordPolyMul (c : I₁ → J →₀ F) {a d : ℕ} (f : CliffordExtPolyTerm F J I₁ c a)
 (g : CliffordExtPolyTerm F J I₁ c d) : CliffordExtPolyTerm F J I₁ c (a + d) :=
 let j := Classical.decEq J; let u := (@instUnion J j).1; let s := (@instSDiff J j).1
 ⟨fun q => (finsuppSubFinset q.1.2).sum fun v => (finsuppSubFinset (q.1.2 - v)).sum fun w =>
  let t := q.1.2 - v - w; let U := u q.1.1 (@cliffordActive _ _ _ _ j c t)
  (U.powerset ×ˢ U.powerset).sum fun P => if u (s P.1 P.2) (s P.2 P.1) = q.1.1 then if h : #P.1 + 2
   * v.sum (fun _ m => m) = a ∧ #P.2 + 2 * w.sum (fun _ m => m) = d then @cliffordWeight _ _ _ _ j
   (Classical.decEq I₁) c ((@instInter J j).1 P.1 P.2) t * f.1 ⟨(P.1, v), h.1⟩ * g.1 ⟨(P.2, w), h.2⟩
   else 0 else 0⟩
variable (F J I₁) (c : I₁ → J →₀ F)
instance instAddCommGroupCliffordTerm (n : ℕ) : AddCommGroup (CliffordExtPolyTerm F J I₁ c n) :=
 Equiv.addCommGroup ⟨(·.1), .mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩
instance instModuleCliffordTerm (n : ℕ) : Module F (CliffordExtPolyTerm F J I₁ c n) :=
 AddEquiv.module F (⟨⟨(·.1), .mk, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩ : CliffordExtPolyTerm F J I₁ c n ≃+ ExtPolyTerm F J I₁ n)
variable {F J I₁} in
lemma cpx : GAl (CliffordExtPolyTerm F J I₁ c) (fun a => ⟨fun _ => a⟩) (cliffordPolyMul c) ∧ ∀ x y :
 GradedMonoid (CliffordExtPolyTerm F J I₁ c), wB _ (cliffordPolyMul c x.2 y.2) = wB _
 (cliffordPolyMul c y.2 x.2) := by sorry
instance instGOneCliffordExtPoly : GOne (CliffordExtPolyTerm F J I₁ c) := ⟨⟨fun _ => 1⟩⟩
noncomputable instance instGMulCliffordExtPoly : GMul (CliffordExtPolyTerm F J I₁ c) :=
 ⟨cliffordPolyMul c⟩
noncomputable instance instGCommRingCliffordExtPoly : GCommRing (CliffordExtPolyTerm F J I₁ c) where
 __ := mR (cpx c).1 rfl; mul_comm := (cpx c).2; natCast m := ⟨fun _ => m⟩
 intCast m := ⟨fun _ => m⟩; natCast_zero := congrArg _ (funext fun _ => Nat.cast_zero)
 natCast_succ m := congrArg _ (funext fun _ => Nat.cast_succ m)
 intCast_ofNat m := congrArg _ (funext fun _ => Int.cast_natCast m)
 intCast_negSucc_ofNat m := congrArg _ (funext fun _ => Int.cast_negSucc m)
noncomputable instance instGAlgebraCliffordExtPoly : GAlgebra F (CliffordExtPolyTerm F J I₁ c) :=
 wD ⟨⟨fun a => ⟨fun _ => a⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (cpx c).1 rfl
abbrev CliffordExtPolySeries : Type u := ⨁ n : ℕ, CliffordExtPolyTerm F J I₁ c n
noncomputable def cliffordExtGen (j : J) : CliffordExtPolySeries F J I₁ c := of (CliffordExtPolyTerm
 F J I₁ c) 1 ⟨fun q => @ite F (q.1.1 = {j} ∧ q.1.2 = 0) (Classical.propDecidable _) 1 0⟩
theorem cliffordExtGen_sq (j : J) : (∀ r : I₁, (((cliffordExtGen F J I₁ c j) ^ 2) 2).coeff ⟨(∅,
 Finsupp.single r 1), congrArg (0 + 2 * ·) (Finsupp.sum_single_index rfl)⟩ = c r j) ∧ ((∀ j' : J,
 (cliffordExtGen F J I₁ c j') ^ 2 = 0) ↔ c = 0) := by sorry
end
end
noncomputable def altMultiderivEquiv (k F : Type u) [Field k] [CommRing F] [Algebra k F] (n : ℕ) :
    AltMultiderivation k F n ≃ ↥(⨅ t : (Fin n → F) × Fin n × F × F, LinearMap.ker
      (let ev (v : Fin n → F) : AlternatingMap k F F (Fin n) →ₗ[F] F :=
         ⟨⟨(· v), fun _ _ => rfl⟩, fun _ _ => rfl⟩
       let u := Function.update t.1 t.2.1
       ev (u (t.2.2.1 * t.2.2.2)) - (t.2.2.1 • ev (u t.2.2.2) + t.2.2.2 • ev (u t.2.2.1)))) :=
  ⟨fun x => ⟨x.1, (Submodule.mem_iInf _).mpr fun t => sub_eq_zero.mpr
      (x.2 t.1 t.2.1 t.2.2.1 t.2.2.2)⟩,
   fun x => ⟨x.1, fun m l a c => sub_eq_zero.mp ((Submodule.mem_iInf _).mp x.2 (m, l, a, c))⟩,
   fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
noncomputable instance instAddCommGroupAltMultiderivation (k F : Type u) [Field k] [CommRing F]
  [Algebra k F] (n : ℕ) : AddCommGroup (AltMultiderivation k F n) :=
 Equiv.addCommGroup (altMultiderivEquiv k F n)
noncomputable instance instModuleAltMultiderivation (k F : Type u) [Field k] [CommRing F]
  [Algebra k F] (n : ℕ) : Module F (AltMultiderivation k F n) :=
 AddEquiv.module F ⟨altMultiderivEquiv k F n, fun _ _ => (altMultiderivEquiv k F n).apply_symm_apply _⟩
section
open KaehlerDifferential
open Subsingleton (elim)
open DirectSum (lmap lmap_of of of_mul_of)
open Algebra (smul_def)
open Finset hiding smul_def
open Fin hiding sum_const
open Finsupp hiding mul_sum prod_congr prod_pow smul_apply smul_sum sum_congr sum_eq_single
  sum_ite_eq sum_mul update
open IsLocalization hiding mk'
open Function hiding Injective swap
open Fintype (linearIndependent_iff sum_equiv sum_prod_type)
open Equiv (Perm swap)
open Module (Basis Dual)
open Basis (mk_apply repr_self)
open LinearMap (ext_ring ker liftBaseChange mem_ker range)
open LinearEquiv (apply_symm_apply coe_toLinearMap trans_apply)
open Submodule (liftQ mem_bot mem_top smul_mem span span_induction span_le subset_span sum_mem)
open Submodule.Quotient (mk_eq_zero)
open IsFractionRing (injective)
open Derivation (leibniz mk')
open MultilinearMap (alternatization_apply ofSubsingleton)
open List (ofFn ofFn_succ replicate)
open CharTwo (sub_eq_add two_eq_zero)
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
def IsMacLaneSeparable : Prop := ∀ (p : ℕ), p.Prime → ∀ [CharP k p] {n : ℕ} (a : Fin n → k) (y : Fin
  n → F), (∀ x : Fin n → k, (∑ i, x i ^ p * a i) = 0 → ∀ i, x i = 0) → (∑ i, y i ^ p * algebraMap
  k F (a i)) = 0 → ∀ i, y i = 0
end
theorem isMacLaneSeparable_genRatFunc (k I : Type u) [Field k] :
    IsMacLaneSeparable k (GenRatFunc k I) := by sorry
theorem isMacLaneSeparable_infRatFunc (k : Type u) [Field k] :
  IsMacLaneSeparable k (InfRatFunc k) := by sorry
lemma grK (k I : Type u) [Field k] :
  let v (i : I) := D k (GenRatFunc k I) (algebraMap (MvPolynomial I k) _ (.X i))
  LinearIndependent (GenRatFunc k I) v ∧ ⊤ ≤ span (GenRatFunc k I) (.range v) := by sorry
noncomputable def genRatFuncKaehlerBasis (k I : Type u) [Field k] :
  Basis I (GenRatFunc k I) Ω[GenRatFunc k I⁄k] := .mk (grK k I).1 (grK k I).2
def pthPowerSubfield (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Subfield K :=
 (frobenius K p).fieldRange
def IsPExp (p : ℕ) {I : Type u} (α : I →₀ ℕ) : Prop := ∀ i, α i < p
section
variable {K I J : Type u} [CommMonoidWithZero K]
noncomputable def pMonom (v : I → K) (α : I →₀ ℕ) : K := α.prod (v · ^ ·)
end
section
variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
def IsPIndep (s : Set K) : Prop :=
 LinearIndependent (pthPowerSubfield K p) fun a : {a : s →₀ ℕ // IsPExp p a} => pMonom (·.1) a.1
structure PBasis (I : Type u) where
  (val : I → K) (basis : Basis {α : I →₀ ℕ // IsPExp p α} (pthPowerSubfield K p) K)
  basis_apply : ∀ α, basis α = pMonom val α.1
noncomputable def pSpanSubmodule (s : Set K) :
  let sr := (pthPowerSubfield K p).toField.toSemifield.toDivisionSemiring.toSemiring
  let ac := (@Field.toSemifield K _).toDivisionSemiring.toSemiring.toAddCommMonoid
  let md := @Subfield.instModuleSubtypeMem K Field.toDivisionRing K ac
    (@Semiring.toModule K Field.toDivisionRing.toDivisionSemiring.toSemiring) (pthPowerSubfield K p)
  @Submodule (pthPowerSubfield K p) K sr ac md :=
 @Submodule.span (pthPowerSubfield K p) K
  (pthPowerSubfield K p).toField.toSemifield.toDivisionSemiring.toSemiring
  (@Field.toSemifield K _).toDivisionSemiring.toSemiring.toAddCommMonoid
  (@Subfield.instModuleSubtypeMem K Field.toDivisionRing K
    (@Field.toSemifield K _).toDivisionSemiring.toSemiring.toAddCommMonoid
    (@Semiring.toModule K Field.toDivisionRing.toDivisionSemiring.toSemiring) (pthPowerSubfield K p))
  (@Set.range K {α : @Finsupp (@Set.Elem K s) ℕ Nat.instMulZeroClass.toZero // IsPExp p α}
    fun α => @pMonom K (@Set.Elem K s)
      (@Field.toSemifield K _).toCommGroupWithZero.toCommMonoidWithZero (·.1) α.1)
end
section
variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
noncomputable def pthRoot (c : pthPowerSubfield K p) : K := Classical.choose c.2
lemma rt0 : pthRoot (0 : pthPowerSubfield K p) = 0 := by sorry
lemma pBK {I : Type u} [Algebra (ZMod p) K] (B : PBasis K p I) : LinearIndependent K (D (ZMod p) K
    <| B.val ·) ∧ ⊤ ≤ span K (.range (D (ZMod p) K <| B.val ·)) := by sorry
end
noncomputable def pBasisKaehlerBasis {K I : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] (B : PBasis K p I) : Basis I K Ω[K⁄ZMod p] := .mk (pBK B).1 (pBK B).2
section
variable {K M I : Type u} [Field K] [AddCommGroup M] [Module K M] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [Module (ZMod p) M] [IsScalarTower (ZMod p) K M] (B : PBasis K p I)
  (w : I → M)
noncomputable def pBasisDeriv : Derivation (ZMod p) K M :=
 ((pBasisKaehlerBasis B).constr K w).compDer (D (ZMod p) K)
end
structure AdaptedPBasis (k F : Type u) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p] where
  (I₀ I₁ J : Type u) (b₀ : I₀ → k) (b₁ : I₁ → k) (sJ : J → F)
  (kBasis : PBasis k p (I₀ ⊕ I₁)) (fBasis : PBasis F p (I₀ ⊕ J))
  (kBasis_val : kBasis.val = Sum.elim b₀ b₁)
  (fBasis_val : fBasis.val = Sum.elim (algebraMap k F ∘ b₀) sJ)
  k_in_b₀ : ∀ c : k, algebraMap k F c ∈ pSpanSubmodule F p (.range (algebraMap k F ∘ b₀))
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F] (p : ℕ)
theorem exists_adaptedPBasis [Fact p.Prime] [CharP k p] [CharP F p] :
    Nonempty (AdaptedPBasis k F p) := by sorry
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
noncomputable def kaehlerJacobiMap : TensorProduct k F Ω[k⁄ZMod p] →ₗ[F] Ω[F⁄ZMod p] :=
 liftBaseChange F (KaehlerDifferential.map (ZMod p) (ZMod p) k F)
noncomputable abbrev ImperfectionModule : Type u := ker (kaehlerJacobiMap k F p)
noncomputable instance instAddCommGroupImperfectionModule :
    AddCommGroup (ImperfectionModule k F p) := Submodule.addCommGroup _
noncomputable instance instModuleImperfectionModule :
    Module F (ImperfectionModule k F p) := Submodule.module _
end
noncomputable def iEx {I₀ I' : Type u} {p : ℕ} [hp : Fact p.Prime] (α : {α : I₀ →₀ ℕ // IsPExp p α})
  : {β : I₀ ⊕ I' →₀ ℕ // IsPExp p β} := ⟨α.1.mapDomain .inl, Sum.rec (fun i => (mapDomain_apply_of_injective
  Sum.inl_injective α.1 i).symm ▸ α.2 i) fun j => (@mapDomain_of_notMem_range _ _ _ _ Sum.inl α.1
  (.inr j) fun ⟨_, h⟩ => Sum.inl_ne_inr h).symm ▸ hp.1.pos⟩
lemma iEJ {I₀ I' : Type u} {p : ℕ} [Fact p.Prime] : Function.Injective (@iEx I₀ I' p _) := by sorry
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p] [CharP F p]
lemma adS [Algebra (ZMod p) F] (A : AdaptedPBasis k F p) (w : A.J → F) (c : k) (x : F) :
    let z := pBasisDeriv A.fBasis (Sum.elim 0 w)
    z (c • x) = c • z x := by sorry
noncomputable def adaptedDeriv [Algebra (ZMod p) F] (A : AdaptedPBasis k F p) (w : A.J → F) :
  Derivation k F F := let Δ := pBasisDeriv A.fBasis (Sum.elim 0 w)
 ⟨⟨⟨Δ, Δ.map_add⟩, adS A w⟩, Δ.map_one_eq_zero, Δ.leibniz⟩
section
variable (A : AdaptedPBasis k F p)
noncomputable def adaptedCoordDeriv (j : A.J) : Derivation k F F :=
 let _ := Classical.decEq A.J; @adaptedDeriv k F _ _ _ p _ _ _ (ZMod.algebra F p) A (Pi.single j 1)
lemma adK : LinearIndependent F (D k F <| A.sJ ·) ∧
  ⊤ ≤ span F (.range (D k F <| A.sJ ·)) := by sorry
noncomputable def adaptedKaehlerBasis : Basis A.J F Ω[F⁄k] := .mk (adK A).1 (adK A).2
noncomputable def b1M (r : A.I₁) : {α : A.I₀ →₀ ℕ // IsPExp p α} →₀ F :=
 mapRange pthRoot rt0 (comapDomain iEx (A.fBasis.basis.repr (algebraMap k F (A.b₁ r))) iEJ.injOn)
noncomputable def b₁Coeff (r : A.I₁) : {α : A.I₀ →₀ ℕ // IsPExp p α} →₀ F := b1M A r
end
section
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
  (A : AdaptedPBasis k F p)
theorem isMacLaneSeparable_iff_imperfection : (IsMacLaneSeparable k F ↔ IsEmpty A.I₁) ∧
    (IsMacLaneSeparable k F ↔ Subsingleton (ImperfectionModule k F p)) := by sorry
end
end
section
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F]
noncomputable def derivationToBarCochain (Δ : Derivation k F F) : BarCochain k F 1 :=
 ofSubsingleton k F F 0 Δ.toLinearMap
lemma dBC (d : Derivation k F F) : derivationToBarCochain d ∈ barCocycles k F 1 := by sorry
noncomputable def cartierElemChain (b : Basis (Option ι) k F) (p : ℕ) (e : F) :
  NormChain b 2 := ∑ l ∈ Ico 1 p, e ^ (p - 1 - l) • normChainGen b 2 1 ![e, e ^ l]
variable (k F)
lemma dBB : Bijective fun d : Derivation k F F => barHHMk (derivationToBarCochain d) (dBC d) :=
  by sorry
noncomputable def derivationEquivBarHHOne : Derivation k F F ≃ₗ[F] BarHH k F 1 := .ofBijective ⟨⟨fun
  Δ => barHHMk (derivationToBarCochain Δ) (dBC Δ), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (dBB k F)
end
noncomputable def derivationEquivHHOne (k F : Type u) [Field k] [Field F] [Algebra k F] : Derivation
  k F F ≃ₗ[F] HH k F 1 := (derivationEquivBarHHOne k F).trans (yonedaLinearEquivBarHH k F 1).symm
def HasOrderTwoHasseSchmidt {k F : Type u} [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k
  F F) : Prop := ∃ E : F →ₗ[k] F, E 1 = 0 ∧ ∀ x y, E (x * y) = x * E y + y * E x + D x * D y
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
section
variable {p : ℕ} [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
variable (k F p)
lemma exW : ∃ E : Dual F (ImperfectionModule k F p) →ₗ[F] BarHH k F 2, ∀ g (L : F ⊗[k] Ω[k⁄ZMod p]
    →ₗ[F] F) (q : F →+ F) (f : barCocycles k F 2), (∀ w : ImperfectionModule k F p, L w.1 = g w) →
    (∀ (a : k) x, q (a • x) = algebraMap k F a * q x + x * L (1 ⊗ₜ D (ZMod p) k a)) → (∀ x y, f.1
    ![x, y] = x * q y - q (x * y) + y * q x) → E g = Submodule.Quotient.mk f := by sorry
noncomputable def wittBarEmbed : Dual F (ImperfectionModule k F p) →ₗ[F] BarHH k F 2 :=
 Classical.choose (exW k F p)
noncomputable def wittEmbed : Dual F (ImperfectionModule k F p) →ₗ[F] HH k F 2 :=
 (yonedaLinearEquivBarHH k F 2).symm.toLinearMap.comp (wittBarEmbed k F p)
end
noncomputable def cartierCycle {ι : Type u} {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
  (A : AdaptedPBasis k F p) (b : Basis (Option ι) k F) (r : A.I₁) : NormChain b 2 :=
 -(b₁Coeff A r).sum fun a e => algebraMap k F (pMonom A.b₀ a.1) • cartierElemChain b p e
end
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
theorem wittEmbed_injective_and_not_isNilpotent (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p]
    [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F] : Function.Injective
    (wittEmbed k F p) ∧ ∀ g : Dual F (ImperfectionModule k F p), g ≠ 0 → ¬ IsNilpotent (of (HH k F)
    2 (wittEmbed k F p g)) := by sorry
theorem degreeOne_hasseSchmidt_dichotomy_odd (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p]
    (p2 : p ≠ 2) (D : Derivation k F F) :
    (of (HH k F) 1 (derivationEquivHHOne k F D)) ^ 2 = 0 := by sorry
variable [CharP k 2] [CharP F 2] [Algebra (ZMod 2) k] [Algebra (ZMod 2) F]
  [IsScalarTower (ZMod 2) k F]
lemma exQ : ∃ q : Derivation k F F →ₛₗ[frobenius F 2] Dual F (ImperfectionModule k F 2), ∀ d,
    wittBarEmbed k F 2 (q d) = barHHMk (barCup (derivationToBarCochain d) (derivationToBarCochain
    d)) (barCup_cocycle (dBC d) (dBC d)) := by sorry
noncomputable def frobeniusCartierSq : Derivation k F F →ₛₗ[frobenius F 2] Dual F
  (ImperfectionModule k F 2) := Classical.choose (exQ k F)
theorem degreeOne_hasseSchmidt_dichotomy_charTwo (D : Derivation k F F) :
    let d₁ : ⨁ n : ℕ, HH k F n := of (HH k F) 1 (derivationEquivHHOne k F D)
    d₁ ^ 2 = of (HH k F) 2 (wittEmbed k F 2 (frobeniusCartierSq k F D)) ∧
    (d₁ ^ 2 = 0 ↔ frobeniusCartierSq k F D = 0) ∧
    (frobeniusCartierSq k F D = 0 ↔ HasOrderTwoHasseSchmidt D) ∧
    (d₁ ^ 2 ≠ 0 → ¬ IsNilpotent d₁) := by sorry
end
theorem charTwo_height_contrast :
  let F₂ : Type u := ULift.{u} (ZMod 2); let K : Type u := FractionRing (Polynomial F₂)
  let _ : CharP K 2 := charP_of_injective_algebraMap (injective (Polynomial F₂) K) 2
  let alg₁ : Algebra K K := RingHom.toAlgebra (frobenius K 2)
  let alg₂ : Algebra K K := RingHom.toAlgebra ((frobenius K 2).comp (frobenius K 2))
  (∃ D₁ : @Derivation K K K _ _ _ alg₁ _ alg₁.toModule, ¬ @HasOrderTwoHasseSchmidt K K _ _ alg₁ D₁
   ∧ (of (@HH K K _ _ alg₁) 1 (@derivationEquivHHOne K K _ _ alg₁ D₁)) ^ 2 ≠ 0 ∧ ¬ IsNilpotent
   (of (@HH K K _ _ alg₁) 1 (@derivationEquivHHOne K K _ _ alg₁ D₁))) ∧
  (Nontrivial (@HH K K _ _ alg₂ 1) ∧ (∀ D : @Derivation K K K _ _ _ alg₂ _ alg₂.toModule,
   @HasOrderTwoHasseSchmidt K K _ _ alg₂ D) ∧
   (∀ x : @HH K K _ _ alg₂ 1, (of (@HH K K _ _ alg₂) 1 x) ^ 2 = 0) ∧
   ¬ @IsMacLaneSeparable K K _ _ alg₂ ∧
   ∃ y : @HH K K _ _ alg₂ 2, ¬ IsNilpotent (of (@HH K K _ _ alg₂) 2 y)) := by sorry
section
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F]
section
variable (b : Basis (Option ι) k F)
noncomputable def normExtChain : (n : ℕ) → (Fin n → F) → NormChain b n
  | 0, _ => .single elim0 1
  | m + 1, v => normChainCast b (Nat.add_comm 1 m)
      (normShuf b 1 m (normChainGen b 1 1 ![v 0]) (normExtChain m (tailTuple v)))
end
lemma bcL {n} (f : BarCochain k F n) (hf : f ∈ barCocycles k F n) (v : Fin n → F) (i : Fin n) (x y :
    F) : f.alternatization (update v i (x * y)) = x * f.alternatization (update v i y) + y *
    f.alternatization (update v i x) := by sorry
noncomputable def barCocycleToAltMultideriv (n : ℕ) (f : BarCochain k F n) (hf : f ∈ barCocycles k F
  n) : AltMultiderivation k F n := ⟨f.alternatization, bcL f hf⟩
noncomputable def barCocycleToAltForm {n : ℕ} (f : barCocycles k F n) : AltForm F Ω[F⁄k] n :=
  surjInv (altFormKaehlerToMultideriv_bijective k F n).2 (barCocycleToAltMultideriv n f.1 f.2)
section
variable (k F)
lemma bHA (n : ℕ) : let c : barCocycles k F n → _ := barCocycleToAltForm
  (∀ a b, c (a + b) = c a + c b) ∧ (∀ (r : F) a, c (r • a) = r • c a) ∧
  ∀ a ∈ (barCoboundaries k F n).comap (barCocycles k F n).subtype, c a = 0 := by sorry
noncomputable def barHHToAltForm (n : ℕ) : BarHH k F n →ₗ[F] AltForm F Ω[F⁄k] n :=
 liftQ _ ⟨⟨barCocycleToAltForm, (bHA k F n).1⟩, (bHA k F n).2.1⟩ (bHA k F n).2.2
lemma hAA : let L := lmap (barHHToAltForm k F); (L 1 = 1 ∧ ∀ x y, L (x * y) = L x * L y) ∧ ∀ c : F,
    L (algebraMap F _ c) = algebraMap F _ c := by sorry
end
end
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
noncomputable def hhToAltAlg : (⨁ n : ℕ, HH k F n) →ₐ[F] AltAlgebra F Ω[F⁄k] :=
 (AlgHom.ofLinearMap (lmap (barHHToAltForm k F)) (hAA k F).1.1 (hAA k F).1.2).comp
  (yonedaAlgebraEquivBarCohomology k F).toAlgHom
end
section
variable {k F ι : Type u} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP k p]
  [CharP F p]
section
variable (A : AdaptedPBasis k F p)
noncomputable def cartierActiveJ (r : A.I₁) : Finset A.J := let _ := Classical.decEq A.J
 (b₁Coeff A r).support.biUnion fun a =>
  ((adaptedKaehlerBasis A).repr (D k F (b₁Coeff A r a))).support
variable [LinearOrder A.J] (b : Basis (Option ι) k F)
noncomputable def cartierModCycle (r : A.I₁) : NormChain b 2 :=
 let s := cartierActiveJ A r; let c := b₁Coeff A r
 if p = 2 then cartierCycle A b r + ∑ q ∈ (s ×ˢ s).filter (fun q => q.1 < q.2), (∑ a ∈ c.support,
  algebraMap k F (pMonom A.b₀ a.1) * adaptedCoordDeriv A q.1 (c a) *
  adaptedCoordDeriv A q.2 (c a)) • normExtChain b 2 ![A.sJ q.1, A.sJ q.2] else cartierCycle A b r
noncomputable def cartierDivProdList (μ : A.I₁ →₀ ℕ) :
    (L : List A.I₁) → NormChain b (2 * (L.map μ).sum)
  | [] => .single elim0 1
  | r :: L => normChainCast b (Nat.mul_add 2 (μ r) _).symm (normShuf b _ _
      (normDivPow b (cartierModCycle A b r) (μ r)) (cartierDivProdList μ L))
noncomputable def thetaCycle (n : ℕ) (q : ExtPolyIdx A.J A.I₁ n) : NormChain b n :=
 let _ := @linearOrderOfSTO A.I₁ WellOrderingRel _ (Classical.decRel _)
 normChainCast b ((congrArg (#q.1.1 + 2 * ·) (((q.1.2.support.sort_perm_toList _).map
  q.1.2).sum_eq.trans (sum_map_toList _ _))).trans q.2)
  (normShuf b _ _ (normExtChain b _ (A.sJ <| q.1.1.orderEmbOfFin rfl ·))
   (cartierDivProdList A b q.1.2 (q.1.2.support.sort (· ≤ ·))))
end
section
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
  (A : AdaptedPBasis k F p) [LinearOrder A.J] (b : Basis (Option ι) k F)
lemma thetaCycle_mem_cycles (hb : b none = 1) (n : ℕ) (q : ExtPolyIdx A.J A.I₁ n) :
  thetaCycle A b n q ∈ normCycles b n := by sorry
noncomputable def thetaClass (hb : b none = 1) (n : ℕ) (q : ExtPolyIdx A.J A.I₁ n) : NormHH b n :=
 Submodule.Quotient.mk ⟨thetaCycle A b n q, thetaCycle_mem_cycles A b hb n q⟩
theorem thetaClass_linearIndependent (hb : b none = 1) (n : ℕ) :
    LinearIndependent F (thetaClass A b hb n) := by sorry
end
end
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Fact (Nat.Prime 2)] [CharP k 2]
  [CharP F 2]
noncomputable def frobeniusCartierMatrix (A : AdaptedPBasis k F 2) (r : A.I₁) : A.J →₀ F :=
 (b1M A r).sum fun a e => algebraMap k F (pMonom A.b₀ a.1) •
  mapRange (· ^ 2) (zero_pow two_ne_zero) ((adaptedKaehlerBasis A).repr (D k F e))
end
end
section
open Finset Submodule Submodule.Quotient Finsupp
theorem barHHToAltForm_bijective {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hsep : IsMacLaneSeparable k F) (n : ℕ) : Function.Bijective (barHHToAltForm k F n) := by sorry
end
lemma hhToAltAlg_bijective (k F : Type u) [Field k] [Field F] [Algebra k F]
    (hsep : IsMacLaneSeparable k F) : Function.Bijective (hhToAltAlg k F) := by sorry
noncomputable def hochschildCohomology_hkr_algebra {k F : Type u} [Field k] [Field F] [Algebra k F]
  (hsep : IsMacLaneSeparable k F) : (⨁ n : ℕ, HH k F n) ≃ₐ[F] AltAlgebra F (Ω[F ⁄ k]) :=
 AlgEquiv.ofBijective (hhToAltAlg k F) (hhToAltAlg_bijective k F hsep)
section
open DirectSum Function
variable {k F i : Type u} [Field k] [Field F] [Algebra k F]
noncomputable def eH {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p] [Algebra (ZMod p) k]
 [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F] (A : AdaptedPBasis k F p) [LinearOrder A.J]
 {b : Module.Basis (Option i) k F} (hb : b none = 1) (n : ℕ) :
 BarHH k F n →ₗ[F] ExtPolyTerm F A.J A.I₁ n :=
 .pi fun q => .applyₗ (R := F) (thetaClass A b hb n q) ∘ₗ barHHToDualNormHH b hb n
noncomputable def cH5 [Fact (Nat.Prime 2)] [CharP k 2] [CharP F 2] [Algebra (ZMod 2) k]
 [Algebra (ZMod 2) F] [IsScalarTower (ZMod 2) k F] (A : AdaptedPBasis k F 2) [LinearOrder A.J]
 {b : Module.Basis (Option i) k F} (hb : b none = 1) (n : ℕ) :
 BarHH k F n →ₗ[F] CliffordExtPolyTerm F A.J A.I₁ (frobeniusCartierMatrix A) n :=
 ⟨⟨.mk, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ eH A hb n
def GA {T : ℕ → Type u} [∀ n, AddCommGroup (T n)] [∀ n, Module F (T n)] [GRing T] [GAlgebra F T]
 (f : ∀ n, BarHH k F n →ₗ[F] T n) : Prop := let L := lmap f
 (L 1 = 1 ∧ ∀ x y, L (x * y) = L x * L y) ∧ (∀ r, L (algebraMap F _ r) = algebraMap F _ r) ∧
 Bijective L
noncomputable def mG {T : ℕ → Type u} [∀ n, AddCommGroup (T n)] [∀ n, Module F (T n)] [GRing T]
 [GAlgebra F T] (f : ∀ n, BarHH k F n →ₗ[F] T n) (h : GA f) :
 (⨁ n : ℕ, HH k F n) ≃ₐ[F] ⨁ n : ℕ, T n := let L := lmap f
 (yonedaAlgebraEquivBarCohomology k F).trans
  (.ofBijective ⟨⟨⟨⟨L, h.1.1⟩, h.1.2⟩, map_zero L, map_add L⟩, h.2.1⟩ h.2.2)
end
section
open Finset Finsupp Function GradedMonoid Subalgebra KaehlerDifferential
variable {k F i : Type u} [Field k] [Field F] [Algebra k F] {b : Module.Basis (Option i) k F}
section
variable {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p] {A : AdaptedPBasis k F p}
variable [LinearOrder A.J]
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
lemma oG (A : AdaptedPBasis k F p) [LinearOrder A.J] (hp2 : p ≠ 2) (hb : b none = 1) :
 GA (eH A hb) := by sorry
end
section
variable [Fact (Nat.Prime 2)] [CharP k 2] [CharP F 2] [Algebra (ZMod 2) k] [Algebra (ZMod 2) F]
 [IsScalarTower (ZMod 2) k F] (A : AdaptedPBasis k F 2) [LinearOrder A.J] (hb : b none = 1)
lemma eG : GA (cH5 A hb) := by sorry
end
end
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
noncomputable def hochschildCohomology_general_oddCharP {p : ℕ} [Fact p.Prime] [CharP k p]
 [CharP F p] (hp2 : p ≠ 2) (A : AdaptedPBasis k F p) [LinearOrder A.J] :
 (⨁ n : ℕ, HH k F n) ≃ₐ[F] CompletedExtPolySeries F A.J A.I₁ :=
 let _ := ZMod.algebra k p; let _ := ZMod.algebra F p
 have : IsScalarTower (ZMod p) k F := .of_algebraMap_eq' (RingHom.ext_zmod ..)
 let hb := (exists_normBasis k F).choose_spec.choose_spec; mG (eH A hb) (oG A hp2 hb)
noncomputable def hochschildCohomology_general_charTwo [CharP k 2] [CharP F 2]
 (A : AdaptedPBasis k F 2) [LinearOrder A.J] :
 (⨁ n : ℕ, HH k F n) ≃ₐ[F] CliffordExtPolySeries F A.J A.I₁ (frobeniusCartierMatrix A) :=
 let _ := Fact.mk Nat.prime_two
 let _ := ZMod.algebra k 2; let _ := ZMod.algebra F 2
 have : IsScalarTower (ZMod 2) k F := .of_algebraMap_eq' (RingHom.ext_zmod ..)
 let hb := (exists_normBasis k F).choose_spec.choose_spec; mG (cH5 A hb) (eG A hb)
end
section
open DirectSum Finset Function Set Algebra
noncomputable def hochschildCohomology_genRatFunc (k I : Type u) [Field k] [LinearOrder I] :
 (⨁ n : ℕ, HH k (GenRatFunc k I) n) ≃ₐ[GenRatFunc k I]
  CompletedExteriorSeries (GenRatFunc k I) I :=
 (@hochschildCohomology_hkr_algebra k _ _ _ _ (isMacLaneSeparable_genRatFunc k I)).trans
  (altAlgebraEquivSeries (genRatFuncKaehlerBasis k I))
noncomputable def hochschildCohomology_infRatFunc (k : Type u) [Field k] :
 (⨁ n : ℕ, HH k (InfRatFunc k) n) ≃ₐ[InfRatFunc k]
  CompletedExteriorSeries (InfRatFunc k) (ULift.{u} ℕ) :=
 hochschildCohomology_genRatFunc k (ULift.{u} ℕ)
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
theorem separable_kaehlerZero_hh_vanishing (hsep : IsMacLaneSeparable k F)
 (hΩ : Subsingleton (Ω[F⁄k])) (n : ℕ) (hn : 1 ≤ n) : Subsingleton (HH k F n) := by sorry
theorem perfect_target_hh_vanishing (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p]
 [PerfectField F] (hsep : IsMacLaneSeparable k F) (n : ℕ) (hn : 1 ≤ n) : Subsingleton (HH k F n) :=
  by sorry
noncomputable def exteriorDerToHH
 (hsq : ∀ D : Derivation k F F, (of (HH k F) 1 (derivationEquivHHOne k F D)) ^ 2 = 0) :
 ExteriorAlgebra F (Derivation k F F) →ₐ[F] ⨁ n : ℕ, HH k F n :=
 ExteriorAlgebra.lift F ⟨lof F ℕ (HH k F) 1 ∘ₗ (derivationEquivHHOne k F).toLinearMap,
  fun D => (sq _).symm.trans (hsq D)⟩
lemma separable_derivation_sq_zero (hsep : IsMacLaneSeparable k F) (D : Derivation k F F) :
 (of (HH k F) 1 (derivationEquivHHOne k F D)) ^ 2 = 0 := by sorry
theorem exteriorDerToHH_injective_and_generation (hsep : IsMacLaneSeparable k F) :
 let ι := exteriorDerToHH k F (separable_derivation_sq_zero k F hsep)
 Injective ι ∧ ((Bijective ι ↔ adjoin F (range (of (HH k F) 1)) = ⊤) ∧
  (adjoin F (range (of (HH k F) 1)) = ⊤ ↔ ∃ N : ℕ, adjoin F (⋃ i ≤ N, range (of (HH k F) i)) = ⊤) ∧
  ((∃ N : ℕ, adjoin F (⋃ i ≤ N, range (of (HH k F) i)) = ⊤) ↔ Module.Finite F (Ω[F⁄k]))) := by sorry
end
theorem infRatFunc_not_finitely_deg_generated (k : Type u) [Field k] (N : ℕ) :
 adjoin (InfRatFunc k) (⋃ i ≤ N, range (of (HH k (InfRatFunc k)) i)) ≠ ⊤ := by sorry
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
theorem separable_charP_pow_prime_zero (p : ℕ) [hp : Fact p.Prime] [CharP k p]
 (hsep : IsMacLaneSeparable k F) (x : ⨁ n : ℕ, HH k F n) (hx0 : x 0 = 0) : x ^ p = 0 := by sorry
theorem separable_charP_nilpotence (p : ℕ) [Fact p.Prime] [CharP k p]
 (hsep : IsMacLaneSeparable k F) (x : ⨁ n : ℕ, HH k F n) (hx0 : x 0 = 0) : IsNilpotent x := by sorry
theorem separable_charTwo_sq_zero [CharP k 2] (hsep : IsMacLaneSeparable k F)
 (x : ⨁ n : ℕ, HH k F n) (hx0 : x 0 = 0) : x ^ 2 = 0 := by sorry
theorem nonNilpotent_iff_general :
 (∃ x : ⨁ n : ℕ, HH k F n, x 0 = 0 ∧ ¬ IsNilpotent x) ↔
  (ringChar k = 0 ∧ ¬ Module.Finite F (Ω[F⁄k])) ∨ (ringChar k ≠ 0 ∧ ¬ IsMacLaneSeparable k F) :=
  by sorry
theorem augmentationIdeal_nilpotent_iff :
 (∃ N : ℕ, ∀ f : Fin N → ⨁ n : ℕ, HH k F n, (∀ i, f i 0 = 0) → (List.ofFn f).prod = 0) ↔
  (IsMacLaneSeparable k F ∧ Module.Finite F (Ω[F⁄k])) := by sorry
theorem augmentationIdeal_bounded_nilpotence_iff :
 (∃ N : ℕ, ∀ x : ⨁ n : ℕ, HH k F n, x 0 = 0 → x ^ N = 0) ↔
  ((ringChar k = 0 ∧ Module.Finite F (Ω[F⁄k])) ∨ (ringChar k ≠ 0 ∧ IsMacLaneSeparable k F)) :=
  by sorry
end
section
variable (k : Type u) [Field k]
noncomputable def infRatFuncSymplecticDivPow (m : ℕ) : ⨁ n : ℕ, HH k (InfRatFunc k) n :=
 (hochschildCohomology_infRatFunc k).symm (of (ExteriorSeriesTerm (InfRatFunc k) (ULift.{u} ℕ))
  (2 * m) (symplecticDivPowSeries (InfRatFunc k) m))
noncomputable def infRatFuncSymplectic : ⨁ n : ℕ, HH k (InfRatFunc k) n :=
 (hochschildCohomology_infRatFunc k).symm (symplecticSeries (InfRatFunc k))
theorem infRatFuncSymplectic_properties :
 (infRatFuncSymplectic k 0 = 0) ∧ (∀ m : ℕ, infRatFuncSymplecticDivPow k m ≠ 0 ∧
  (infRatFuncSymplectic k) ^ m = m.factorial • infRatFuncSymplecticDivPow k m) ∧
 (ringChar k = 0 → ¬ IsNilpotent (infRatFuncSymplectic k)) ∧ (∀ (p : ℕ) [Fact p.Prime] [CharP k p],
  (infRatFuncSymplectic k) ^ (p - 1) ≠ 0 ∧ (infRatFuncSymplectic k) ^ p = 0) ∧
 (∀ N : ℕ, ∃ f : Fin N → ⨁ n : ℕ, HH k (InfRatFunc k) n,
  (∀ i, f i 0 = 0) ∧ (List.ofFn f).prod ≠ 0) := by sorry
theorem infRatFunc_nonNilpotent_iff :
 (∃ x : ⨁ n : ℕ, HH k (InfRatFunc k) n, x 0 = 0 ∧ ¬ IsNilpotent x) ↔ ringChar k = 0 := by sorry
end
end
end Mathoverflow490678
end
