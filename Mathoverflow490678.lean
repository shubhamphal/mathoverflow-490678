module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/-!
# Hochschild Cohomology Algebra and Nilpotence Dichotomy of Field Extensions

For an arbitrary field extension `k <= F`, we determine the Yoneda Hochschild cohomology algebra
`HH*_k(F, F) = Sum_n Ext^n_{F (x)_k F}(F, F)`, its finite-degree generation locus, and its exact
nilpotence dichotomy across all characteristics and cardinalities, resolving MathOverflow Question
490678 (Fernando Muro, https://mathoverflow.net/questions/490678).
-/

@[expose] public section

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
/-- Enveloping ring. -/
abbrev EnvelopingAlgebra : Type u := TensorProduct k F F
/-- Diagonal module. -/
noncomputable def diagonalModule : ModuleCat.{u} (EnvelopingAlgebra k F) :=
 @ModuleCat.of (EnvelopingAlgebra k F) _ F _ (Module.compHom F (lmul' k (S := F)).toRingHom)
/-- Hochschild `HH^n`. -/
abbrev HH (n : ℕ) : Type u := Ext.{u} (diagonalModule k F) (diagonalModule k F) n
/-- `HH^0` unit. -/
noncomputable instance instGOneHH : GOne (HH k F) := ⟨Ext.mk₀ (𝟙 _)⟩
/-- Yoneda cup. -/
noncomputable instance instGMulHH : GMul (HH k F) := ⟨fun a b => a.comp b rfl⟩
/-- `HH` graded ring. -/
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
/-- Left `F`-module. -/
noncomputable instance instModuleHH (n : ℕ) : Module F (HH k F n) :=
 Module.compHom (HH k F n) (includeLeftRingHom : F →+* EnvelopingAlgebra k F)
lemma gSm {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] [GRing A] [∀ n, Module F (A n)]
  (h : ∀ (c : F) {i j} (a : A i) (b : A j), GMul.mul (c • a) b = c • GMul.mul a b ∧
   GMul.mul a (c • b) = c • GMul.mul a b) (c : F) (x y : ⨁ n, A n) :
  c • x * y = c • (x * y) ∧ x * c • y = c • (x * y) := by
 induction x using DirectSum.induction_on <;> [simp; (induction y using DirectSum.induction_on <;>
  [simp; simp [← of_smul (R := F), of_mul_of, (h c ..).1, (h c ..).2]; simp_all [mul_add]]);
  simp_all [add_mul]]
/-- `HH` `F`-algebra. -/
noncomputable instance instAlgebraHH : Algebra F (⨁ n : ℕ, HH k F n) :=
 let h := gSm F (A := HH k F) fun c _ _ a b =>
  ⟨a.smul_comp b rfl (includeLeftRingHom c), a.comp_smul b rfl (includeLeftRingHom c)⟩
 .ofModule (fun c x y => (h c x y).1) fun c x y => (h c x y).2
end
/-- Function field. -/
abbrev GenRatFunc (k : Type u) [Field k] (I : Type u) : Type u := FractionRing (MvPolynomial I k)
/-- Field `k(x_i)`. -/
abbrev InfRatFunc (k : Type u) [Field k] : Type u := GenRatFunc k (ULift.{u} ℕ)
private lemma ji {M : Type u} [AddCommGroup M] (n) (x : M) :
  (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • x = x := by
 rw [smul_smul, ← pow_add, ← two_mul, (even_two_mul n).neg_one_pow, one_zsmul]
section
variable {α : Type u}
def tailTuple {n : ℕ} (m : Fin (n + 1) → α) : Fin n → α := fun i => m i.succ
def initTuple {n : ℕ} (m : Fin (n + 1) → α) : Fin n → α := fun i => m i.castSucc
def contractTuple [Mul α] {n : ℕ} (j : Fin n) (m : Fin (n + 1) → α) : Fin n → α :=
 fun i => if i.1 < j.1 then m i.castSucc else if i.1 = j.1 then m j.castSucc * m j.succ
  else m i.succ
private lemma i8 [Mul α] {n} (x : α) (m : Fin (n + 1) -> α) :
  contractTuple 0 (Fin.cons x m) = Fin.cons (x * m 0) (tailTuple m) ∧
  ∀ j : Fin n, contractTuple j.succ (Fin.cons x m) = Fin.cons x (contractTuple j m) :=
 ⟨funext (Fin.cases rfl fun _ => rfl), fun _ => funext <| Fin.cases rfl fun _ => by
  simp only [contractTuple, Fin.val_succ, Fin.cons_succ]; split_ifs <;> first | rfl | omega⟩
end
section
open Function Fin LinearMap
variable (k F : Type u) [Field k] [CommRing F] [Algebra k F]
/-- Bar cochains. -/
abbrev BarCochain (n : ℕ) : Type u := MultilinearMap k (fun _ : Fin n => F) F
variable {k F}
private def gq {n} (φ : (Fin n -> F) -> F) (h : ∀ w l, ∃ g : F →ₗ[k] F, ∀ z, φ (update w l z) = g z)
    : BarCochain k F n :=
  have q [d : DecidableEq (Fin n)] : _ := elim d (instDecidableEqFin _) ▸ h
  ⟨φ, fun w l _ _ => by obtain ⟨_, e⟩ := q w l; simp [e],
   fun w l _ _ => by obtain ⟨_, e⟩ := q w l; simp [e]⟩
def hochschildCoboundaryApply {n : ℕ} (f : BarCochain k F n) (m : Fin (n + 1) → F) : F :=
 m 0 * f (tailTuple m) + (∑ j : Fin n, (-1 : ℤ) ^ (j.1 + 1) • f (contractTuple j m)) +
  (-1 : ℤ) ^ (n + 1) • (f (initTuple m) * m (Fin.last n))
lemma dLaw {n : ℕ} (f : BarCochain k F n) : let δ := hochschildCoboundaryApply (n := n)
    (∀ [DecidableEq (Fin (n + 1))] m l x,
      (∀ y, δ f (update m l (x + y)) = δ f (update m l x) + δ f (update m l y)) ∧
      ∀ c : k, δ f (update m l (c • x)) = c • δ f (update m l x)) ∧
    (∀ g m, δ (f + g) m = δ f m + δ g m) ∧ ∀ (c : F) m, δ (c • f) m = c • δ f m :=
  let L := mulLeft k; let R := mulRight k
  let D : BarCochain k F (n + 1) :=
    gq (fun w => w 0 * f (tail w)) (fun w => cases ⟨R (f (tail w)), by simp [R]⟩ fun i =>
      ⟨L (w 0) ∘ₗ f.toLinearMap (tail w) i, fun _ => by simp [L, i.succ_ne_zero.symm]⟩) +
    (∑ j : Fin n, (-1 : ℤ) ^ (j.1 + 1) • gq (f ∘ contractTuple j) fun w l =>
      let q := f.toLinearMap (contractTuple j w)
      ⟨if h : l.1 < j.1 then q ⟨l.1, h.trans j.2⟩ else if l.1 = j.1 then q j ∘ₗ R (w j.succ)
        else if l.1 = j.1 + 1 then q j ∘ₗ L (w j.castSucc) else q ⟨l.1 - 1, by omega⟩, fun _ => by
          dsimp [q, L, R]; split_ifs <;> refine congrArg f (funext fun _ => ?_) <;> simp only
            [contractTuple, Function.update_apply, Fin.ext_iff, val_castSucc, val_succ] <;>
            split_ifs <;> first | rfl | omega⟩) +
    (-1 : ℤ) ^ (n + 1) • gq (fun w => f (init w) * w (last n)) (fun w => lastCases
      ⟨L (f (init w)), by simp [L]⟩ fun i =>
        ⟨R (w (last n)) ∘ₗ f.toLinearMap (init w) i, fun _ => by simp [R, i.castSucc_lt_last.ne']⟩)
  have e : hochschildCoboundaryApply f = D := funext fun _ => by
    simp [D, hochschildCoboundaryApply]; rfl
  ⟨fun m l x => ⟨e ▸ D.2 m l x, fun c => e ▸ D.3 m l c x⟩,
   fun _ _ => by simp [hochschildCoboundaryApply, mul_add, add_mul, Finset.sum_add_distrib]; abel,
   fun c _ => by simp [hochschildCoboundaryApply, mul_add, Finset.mul_sum, mul_assoc,
     mul_left_comm c]⟩
variable (k F)
/-- Bar coboundary. -/
def hochschildCoboundary (n : ℕ) : BarCochain k F n →ₗ[F] BarCochain k F (n + 1) :=
 ⟨⟨fun f => ⟨hochschildCoboundaryApply f, fun m l x => ((dLaw f).1 m l x).1,
   fun m l c x => ((dLaw f).1 m l x).2 c⟩,
  fun f g => MultilinearMap.ext ((dLaw f).2.1 g)⟩, fun c f => MultilinearMap.ext ((dLaw f).2.2 c)⟩
/-- Bar cocycles. -/
def barCocycles (n : ℕ) : Submodule F (BarCochain k F n) := ker (hochschildCoboundary k F n)
/-- Bar coboundaries. -/
def barCoboundaries : ∀ n : ℕ, Submodule F (BarCochain k F n)
  | 0 => ⊥ | m + 1 => range (hochschildCoboundary k F m)
/-- Cocycle group. -/
instance instAddCommGroupBarCocycles (n : ℕ) : AddCommGroup (barCocycles k F n) :=
 @Submodule.addCommGroup F (BarCochain k F n) _ MultilinearMap.instAddCommGroup _ _
/-- Bar cohomology. -/
abbrev BarHH (n : ℕ) : Type u :=
 barCocycles k F n ⧸ (barCoboundaries k F n).comap (barCocycles k F n).subtype
/-- Constant cochain. -/
def barConst (c : F) : BarCochain k F 0 := .constOfIsEmpty k (fun _ : Fin 0 => F) c
/-- Normalized cochain. -/
def IsNormCochain (n : ℕ) (f : BarCochain k F n) : Prop :=
 ∀ (v : Fin n → F) (i : Fin n), v i = 1 → f v = 0
variable {k F}
/-- Cochain cup. -/
def barCup {r s : ℕ} (f : BarCochain k F r) (g : BarCochain k F s) : BarCochain k F (r + s) :=
 ((⟨⟨fun u => u • g, fun _ _ => MultilinearMap.ext fun _ => add_mul ..⟩,
  fun _ _ => MultilinearMap.ext fun _ => smul_mul_assoc ..⟩ :
  F →ₗ[k] _).compMultilinearMap f).uncurrySum.domDomCongr finSumFinEquiv
private lemma it {r s} (f : BarCochain k F r) (g : BarCochain k F s) (m) :
  barCup f g m = f (m ∘ castAdd s) * g (m ∘ natAdd r) := rfl
private lemma ag {n : ℕ} (f : BarCochain k F n) (v : Fin (n + 1) -> F) :
  hochschildCoboundary k F n f v = v 0 * f (tailTuple v) + (∑ j : Fin n, (-1 : ℤ) ^ (j.1 + 1) •
   f (contractTuple j v)) + (-1 : ℤ) ^ (n + 1) • (v (last n) * f (initTuple v)) := by
 change hochschildCoboundaryApply f v = _; simp [hochschildCoboundaryApply, mul_comm]
private lemma lM {m} (g : BarCochain k F (m + 1)) (x u) : hochschildCoboundary k F (m + 1) g (cons
  x u) = x * g u + u 0 * g (cons x (tailTuple u)) - g (cons (x * u 0) (tailTuple u)) -
  hochschildCoboundary k F m (g.curryLeft x) u := by
 simp [ag, sum_univ_succ, (i8 ..).1, (i8 ..).2, pow_succ (-1 : F),
  ← succ_last, show tailTuple (cons x u) = u from rfl,
  show initTuple (cons x u) = cons x (initTuple u) from funext (cases rfl fun _ => rfl)]; abel
private def ju (p : ℕ) {n} (f : BarCochain k F n) := ∀ v (i : Fin n), i.1 < p -> v i = 1 -> f v = 0
private lemma kq {m} (p : ℕ) {g : BarCochain k F (m + 1)} (hg : ju (p + 1) g) (x u) (i : Fin (m +
    2)) (hi : i.1 ≤ p + 1) (h1 : (cons x u : Fin (m + 2) → F) i = 1) : hochschildCoboundary k F (m +
    1) g (cons x u) = if i = 0 then 0 else -hochschildCoboundary k F m (g.curryLeft x) u := by
  rw [lM]; rcases eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have h0 v : g (cons 1 v) = 0 := hg _ 0 p.succ_pos rfl
    simp [show x = 1 from h1, show g.curryLeft 1 = 0 from MultilinearMap.ext h0, h0,
      show cons (u 0) (tailTuple u) = u from cons_self_tail u]
  · rw [if_neg j.succ_ne_zero, hg u j (Nat.lt_of_succ_le hi) h1]
    rcases eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> [simp [show u 0 = 1 from h1];
      simp [fun y => hg (cons y (tailTuple u)) q.succ (by simpa using hi) h1]]
private lemma ao : ∀ {n : ℕ} {f : BarCochain k F n},
    IsNormCochain k F n f -> IsNormCochain k F (n + 1) (hochschildCoboundary k F n f)
  | 0, _, _, v, i, hi => by cases eq_zero i; simp [ag, hi,
      elim (tailTuple v) (initTuple v)]
  | m + 1, f, hf, v, i, hi => by
    rw [← cons_self_tail v, kq m (fun w r _ => hf w r) _ _ i (by omega) (by simpa)]
    rcases eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> [rfl; exact neg_eq_zero.mpr <|
      ao (f := f.curryLeft _) (fun u s => hf (cons _ u) s.succ) _ j hi]
theorem barConst_mem_cocycles (c : F) : barConst k F c ∈ barCocycles k F 0 := by
 ext; simp [ag, barConst, mul_comm]
/-- Bar class. -/
def barHHMk {n : ℕ} (f : BarCochain k F n) (hf : f ∈ barCocycles k F n) : BarHH k F n :=
 Submodule.Quotient.mk ⟨f, hf⟩
end
section
open Finsupp Finset Function
section
variable {k ι : Type u} [CommRing k] {n : ℕ} (g : Fin n → (ι →₀ k))
noncomputable def piFinsupp : (Fin n → ι) →₀ k :=
 (Fintype.piFinset fun t => (g t).support).sum fun u => single u (∏ t, g t (u t))
private lemma aj (u : Fin n -> ι) : piFinsupp g u = ∏ t : Fin n, g t (u t) := by
 classical simp only [piFinsupp, finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
  Fintype.mem_piFinset, mem_support_iff]; split_ifs with h; · rfl
 obtain ⟨t, ht⟩ := not_forall.mp h; exact (prod_eq_zero (mem_univ t) (not_not.mp ht)).symm
end
section
variable {R α β M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
private lemma dR (f g : (α →₀ R) →ₗ[R] M) (h : ∀ a, f (single a 1) = g (single a 1)) (z) :
  f z = g z := congr($(lhom_ext' fun a => LinearMap.ext_ring (h a)) z)
private lemma i9 (f g : (α →₀ R) →ₗ[R] (β →₀ R) →ₗ[R] M)
  (h : ∀ a c, f (single a 1) (single c 1) = g (single a 1) (single c 1)) (x y) :
  f x y = g x y := dR (f.flip y) (g.flip y) (fun a => dR (f _) (g _) (h a) y) x
end
variable {k F α : Type u} [Field k] [CommRing F] [Algebra k F]
private noncomputable def eZ (R : Type u) [CommRing R] [Algebra k R] (p : F →ₗ[k] α →₀ k) (n) :
    MultilinearMap k (fun _ : Fin n => F) ((Fin n -> α) →₀ R) :=
  have pr [DecidableEq (Fin n)] (m : Fin n -> F) i z (u : Fin n -> α) :
      ∏ t, p (update m i z t) (u t) = p z (u i) * ∏ t ∈ univ.erase i, p (m t) (u t) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self]
    exact congrArg _ (prod_congr rfl fun _ h => by simp [ne_of_mem_erase h])
  ⟨fun v => (piFinsupp fun t => p (v t)).mapRange (algebraMap k R) (map_zero _),
   fun _ _ _ _ => by ext; simp [aj, pr, add_mul],
   fun _ _ c _ => by ext; simp [aj, pr, Algebra.smul_def c (_ : R), mul_assoc]⟩
variable {R : Type u} [CommRing R] [Algebra k R] {p : F →ₗ[k] α →₀ k} {n : ℕ}
private lemma kW {e : α -> F} (pe : ∀ i, p (e i) = single i 1) (v : Fin n -> α) :
  eZ R p n (e ∘ v) = single v 1 := Finsupp.ext fun u => by
 classical rcases eq_or_ne v u with rfl | h; · simp [eZ, aj, pe]
 obtain ⟨t, ht⟩ := Function.ne_iff.mp h
 simp [eZ, aj, pe, h, prod_eq_zero (mem_univ t), ht]
private lemma lH (p1 : p 1 = 0) (w : Fin n -> F) (i) (h : w i = 1) : eZ R p n w = 0 := by
 ext; simp [eZ, aj, prod_eq_zero (mem_univ i), h, p1]
end
/-- Normalized `k`-basis existence. -/
theorem exists_normBasis (k F : Type u) [Field k] [CommRing F] [Nontrivial F]
  [Algebra k F] : ∃ (ι : Type u) (b : Basis (Option ι) k F), b none = 1 :=
 have h : LinearIndepOn k id {(1 : F)} := .singleton one_ne_zero
 ⟨_, (Basis.extend h).reindex (@Equiv.optionSubtypeNe _ (Classical.decEq _)
  ⟨1, h.subset_extend _ rfl⟩).symm, by simp⟩
section
open Abelian Category Algebra.TensorProduct Finsupp Function Preadditive
open ModuleCat (ofHom hom_ext projective_of_free)
open Ext (mk₀ mk₀_bijective mk₀_comp_mk₀)
section
variable (k F : Type u) [Field k] [CommRing F] [Algebra k F]
private abbrev EA := EnvelopingAlgebra k F
private noncomputable abbrev DM := diagonalModule k F
end
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F] (b : Basis ι k F)
private noncomputable abbrev dk (_ : Basis ι k F) (n : ℕ) :=
 ModuleCat.of (EA k F) ((Fin n -> ι) →₀ EA k F)
private noncomputable abbrev gB := eZ (EA k F) b.repr.toLinearMap
private lemma hQ {n} (v : Fin n -> ι) : gB b n (b ∘ v) = single v 1 := kW b.repr_self v
variable (k) in
private noncomputable abbrev tL : F →ₗ[k] EA k F := (TensorProduct.mk k F F).flip 1
variable (k) in
private noncomputable abbrev tR : F →ₗ[k] EA k F := TensorProduct.mk k F F 1
private noncomputable def ie {n} (t : F →ₗ[k] EA k F) : F →ₗ[k] dk b n →ₗ[k] dk b n :=
  ⟨⟨fun x => (LinearMap.lsmul _ _ (t x)).restrictScalars k, fun _ _ => by ext; simp⟩,
   fun _ _ => by ext; simp⟩
private lemma g3 {R β : Type u} [CommRing R] {N : ModuleCat.{u} R}
  {f g : ModuleCat.of R (β →₀ R) ⟶ N} (h : ∀ a, f.hom (single a 1) = g.hom (single a 1)) :
  f = g := hom_ext (lhom_ext' fun a => LinearMap.ext_ring (h a))
private noncomputable def aq (n : ℕ) : dk b (n + 1) ⟶ dk b n :=
 ofHom <| linearCombination _ fun v => tL k (b (v 0)) • single (tailTuple v) 1 +
  (∑ j, (-1 : ℤ) ^ (j.1 + 1) • gB b n (contractTuple j (b ∘ v))) +
  (-1 : ℤ) ^ (n + 1) • tR k (b (v (.last n))) • single (initTuple v) 1
private abbrev dF (x : DM k F) : F := x
private noncomputable def dL {n} (φ : dk b n ⟶ DM k F) : dk b n →ₗ[k] F :=
 ⟨⟨fun z => dF (φ.hom z), map_add _⟩, fun c z => by
  change dF (φ.hom _) = _; rw [← IsScalarTower.algebraMap_smul (EA k F) c, φ.hom.map_smul]
  exact (congrArg (· * dF (φ.hom z)) ((lmul' k (S := F)).commutes c)).trans
   (Algebra.smul_def ..).symm⟩
private noncomputable def pH {n} (f : BarCochain k F n) : dk b n ⟶ DM k F :=
 ofHom (X := dk b n) (Y := DM k F) (linearCombination (EA k F) fun w => f (b ∘ w))
private lemma gl {n} (f : BarCochain k F n) (v) : dF ((pH b f).hom (single v 1)) = f (b ∘ v) :=
 congrArg dF <| (linearCombination_single (R := EA k F) (M := DM k F)
  (v := fun w => (f (b ∘ w) : DM k F)) ..).trans (one_smul ..)
private lemma j8 {n} (f : BarCochain k F n) (x z) : (pH b f).hom (tL k x • z) = (x * dF ((pH b
    f).hom z) : F) ∧ (pH b f).hom (tR k x • z) = (x * dF ((pH b f).hom z) : F) :=
  ⟨((pH b f).hom.map_smul ..).trans (by change x * 1 * _ = _; rw [mul_one]),
   ((pH b f).hom.map_smul ..).trans (by change 1 * x * _ = _; rw [one_mul])⟩
private lemma lj (x y : F) :
  dF ((pH b (barConst k F 1)).hom (single elim0 (x ⊗ₜ[k] y))) = x * y := by
 rw [← smul_single_one, (pH b _).hom.map_smul]; change x * y * dF _ = _
 rw [gl b, show barConst k F 1 _ = 1 from rfl, mul_one]
private noncomputable abbrev iY {n} (φ : dk b n ⟶ DM k F) :=
 (dL b φ).compMultilinearMap (gB b n)
private lemma cH {n} :
    (∀ f : BarCochain k F n, iY b (pH b f) = f) ∧ ∀ φ : dk b n ⟶ DM k F, pH b (iY b φ) = φ :=
  ⟨fun f => Basis.ext_multilinear (fun _ => b) fun v => by
    change dF ((pH b f).hom (gB b n (b ∘ v))) = _; rw [hQ, gl]; rfl,
   fun φ => g3 fun v => (gl b _ v).trans (congrArg (dF ∘ φ.hom) (hQ b v))⟩
private lemma j0 (n) (f : BarCochain k F n) :
  aq b n ≫ pH b f = pH b (hochschildCoboundary k F n f) := g3 fun _ => by
 have pg m : dF ((pH b f).hom (gB b n m)) = f m := congr($((cH b).1 f) m)
 change dF ((pH b f).hom (linearCombination _ _ _)) = dF _
 simp only [linearCombination_single, one_smul, map_add, map_sum, map_zsmul, (j8 b f ..).1,
  (j8 b f ..).2, gl b, pg, ag]; rfl
private lemma eE {n} {f : BarCochain k F n} (hf : f ∈ barCocycles k F n) :
  aq b n ≫ pH b f = 0 := (j0 b n f).trans ((congrArg _ hf).trans (g3 (gl b 0)))
private lemma kn (m) (φ : dk b m ⟶ DM k F) :
  hochschildCoboundary k F m (iY b φ) = iY b (aq b m ≫ φ) := by
 rw [← (cH b).1 (hochschildCoboundary k F m _), ← j0, (cH b).2]
private noncomputable def bH (n) : dk b n →ₗ[k] dk b (n + 1) := lsum k fun v =>
 TensorProduct.lift <| (ie b (tR k)).flip.comp ((gB b (n + 1)).toLinearMap (Fin.cons 0 (b ∘ v)) 0)
private lemma jY (n) (x y : F) (m : Fin n -> F) :
  bH b n (x ⊗ₜ[k] y • gB b n m) = (1 : F) ⊗ₜ[k] y • gB b (n + 1) (Fin.cons x m) :=
 congr($(Basis.ext_multilinear (fun _ => b) (f := ((bH b n).comp
  (ie b (TensorProduct.mk k F F x) y)).compMultilinearMap (gB b n)) (g := (ie b (tR k)
  y).compMultilinearMap ((gB b _).curryLeft x)) fun v => by
  change bH b n (x ⊗ₜ[k] y • gB b n (b ∘ v)) = (1 : F) ⊗ₜ[k] y • gB b _ (Fin.cons x (b ∘ v))
  simp [hQ, bH, ie]) m)
private noncomputable def iX : ∀ n, dk b n →ₗ[k] dk b n
  | 0 => (lsingle elim0).comp ((tR k).comp (dL b (pH b (barConst k F 1))))
  | m + 1 => (bH b m).comp ((aq b m).hom.restrictScalars k)
private lemma lK (n z) : (aq b n).hom (bH b n z) + iX b n z = z :=
  congr($(show ((aq b n).hom.restrictScalars k).comp (bH b n) + iX b n = .id from
    lhom_ext' fun v => TensorProduct.ext <| b.ext fun i => LinearMap.ext fun y => by
      have cf {q} (w : Fin q -> ι) : b ∘ Fin.cons i w = Fin.cons (b i) (b ∘ w) :=
        funext (Fin.cases rfl fun _ => rfl)
      have hs {q} c (w : Fin q -> ι) :
          bH b q (single w (b i ⊗ₜ[k] c)) = single (Fin.cons i w) (1 ⊗ₜ[k] c) := by
        simpa [smul_single', ← cf, hQ] using jY b q (b i) c (b ∘ w)
      change (aq b n).hom (bH b n (single v _)) + iX b n (single v _) = single v _
      rcases n with _ | m
      · obtain rfl := elim v elim0
        simp [hs, aq, iX, show dL b (pH b (barConst k F 1)) _ = b i * y from lj b (b i) y,
          elim (tailTuple _) elim0, elim (initTuple _) elim0,
          smul_add, tmul_mul_tmul, mul_comm y]
      · simp [-smul_single, iX, hs, aq, Fin.sum_univ_succ, cf, (i8 ..).1, (i8 ..).2,
          pow_succ (-1 : ℤ), ← Fin.succ_last, show tailTuple (Fin.cons i v) = v from rfl,
          show initTuple (Fin.cons i v) = Fin.cons i (initTuple v) from
            funext (Fin.cases rfl fun _ => rfl), smul_add, Finset.smul_sum, smul_comm _ (_ : ℤ),
          smul_single', tmul_mul_tmul, jY b m (b i) y,
          show bH b m (single _ ((b i * b (v 0)) ⊗ₜ[k] y)) = _ by
            simpa [smul_single', hQ] using jY b m (b i * b (v 0)) y (b ∘ tailTuple v),
          show tailTuple (b ∘ v) = b ∘ tailTuple v from rfl]; abel) z)
private lemma jQ : ∀ {n} {z : dk b n},
    (match n with | 0 => dL b (pH b (barConst k F 1)) z = 0 | m + 1 => (aq b m).hom z = 0) →
    (aq b n).hom (bH b n z) = z
  | 0, z, h | _ + 1, z, h => by simpa [iX, h] using lK b _ z
private lemma j5 (n) : aq b (n + 1) ≫ aq b n = 0 := g3 fun v => by
  have h u : (aq b n).hom (bH b n ((aq b n).hom u)) = (aq b n).hom u :=
    match n with
    | 0 => jQ b (n := 0) congr($(eE b (barConst_mem_cocycles 1)).hom u)
    | m + 1 => jQ b (n := m + 1) congr($(j5 m).hom u)
  let u := tL k (b (v 0)) • single (tailTuple v) (1 : EA k F)
  change (aq b n).hom ((aq b _).hom _) = 0
  rw [show single v (1 : EA k F) = bH b _ u by
    simpa [u, hQ, ← one_def, show Fin.cons (b (v 0)) (b ∘ tailTuple v) = b ∘ v from
      funext (Fin.cases rfl fun _ => rfl)] using (jY b _ (b (v 0)) 1 (b ∘ tailTuple v)).symm,
    eq_sub_of_add_eq (lK b _ u), map_sub]; exact sub_eq_zero.mpr (h u).symm
private noncomputable def gr : ℕ -> ModuleCat.{u} (EA k F)
  | 0 => DM k F | 1 => .of _ (LinearMap.ker (pH b (barConst k F 1)).hom)
  | m + 2 => .of _ (LinearMap.ker (aq b m).hom)
private noncomputable def ee : ∀ n, dk b n ⟶ gr b n
  | 0 => pH b (barConst k F 1)
  | 1 => ofHom <| (aq b 0).hom.codRestrict _ fun x =>
      congr($(eE b (barConst_mem_cocycles 1)).hom x)
  | m + 2 => ofHom <| (aq b (m + 1)).hom.codRestrict _ fun x => congr($(j5 b m).hom x)
private lemma lR : ∀ n, aq b n ≫ ee b n = 0
  | 0 => eE b (barConst_mem_cocycles 1)
  | 1 | _ + 2 => hom_ext <| LinearMap.ext fun _ => Subtype.ext congr($(j5 b _).hom _)
private lemma kw : ∀ n, Surjective (ee b n).hom
  | 0 => fun y => ⟨single elim0 (tL k (dF y)), (lj b (dF y) 1).trans (mul_one _)⟩
  | 1 => fun ⟨z, h⟩ => ⟨bH b 0 z, Subtype.ext (jQ b (n := 0) (congrArg dF h))⟩
  | m + 2 => fun ⟨z, h⟩ => ⟨bH b (m + 1) z, Subtype.ext (jQ b (n := m + 1) h)⟩
private noncomputable def iD : ∀ n, gr b (n + 1) ⟶ dk b n
  | 0 | _ + 1 => ofHom (Submodule.subtype _)
private lemma jr (n) : ee b (n + 1) ≫ iD b n = aq b n := by cases n <;> rfl
private lemma k4 : ∀ {n : ℕ} (x : dk b n), (ee b n).hom x = 0 -> ∃ y, (iD b n).hom y = x
  | 0, x, h => ⟨⟨x, h⟩, rfl⟩ | 1, x, h | _ + 2, x, h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩
private noncomputable def iq (n : ℕ) : ShortComplex (ModuleCat.{u} (EA k F)) :=
  .mk (iD b n) (ee b n) <| hom_ext <| LinearMap.ext <|
    match n with | 0 => (·.2) | 1 | _ + 2 => fun x => Subtype.ext x.2
private lemma gw (n) : (iq b n).ShortExact :=
  have := (ModuleCat.mono_iff_injective (iq b n).f).mpr (by cases n <;> exact Subtype.val_injective
    )
  have := (ModuleCat.epi_iff_surjective (iq b n).g).mpr (kw b n)
  { exact := (ShortComplex.moduleCat_exact_iff _).mpr (k4 b) }
private lemma kG {n} {Y : ModuleCat.{u} (EA k F)} {u v : gr b n ⟶ Y}
  (h : ee b n ≫ u = ee b n ≫ v) : u = v :=
 have : Epi (ee b n) := (gw b n).epi_g; (cancel_epi _).mp h
private lemma lv {n} {Y : ModuleCat.{u} (EA k F)} (φ : dk b n ⟶ Y) (hφ : aq b n ≫ φ = 0) :
    ∃ g : gr b n ⟶ Y, ee b n ≫ g = φ :=
  let e := (ee b n).hom.quotKerEquivOfSurjective (kw b n)
  let q := Submodule.liftQ (ee b n).hom.ker φ.hom fun u h =>
    let ⟨z, ez⟩ := k4 b u h; let ⟨y, ey⟩ := kw b (n + 1) z
    by rw [← ez, ← ey]; exact congr($(show (ee b _ ≫ iD b n) ≫ φ = 0 by rwa [jr]).hom y)
  ⟨ofHom (q.comp e.symm.toLinearMap),
   hom_ext <| LinearMap.ext fun _ => congrArg q (e.symm_apply_apply (Submodule.Quotient.mk _))⟩
private noncomputable def bD {n} {Y : ModuleCat.{u} (EA k F)} (φ : dk b n ⟶ Y)
  (hφ : aq b n ≫ φ = 0) : { g : gr b n ⟶ Y // ee b n ≫ g = φ } :=
 ⟨(lv b φ hφ).choose, (lv b φ hφ).choose_spec⟩
private noncomputable def dj : ∀ n, Ext.{u} (DM k F) (gr b n) n
  | 0 => .mk₀ (𝟙 _) | n + 1 => (dj n).comp (gw b n).extClass rfl
private lemma h9 {n} {φ : dk b n ⟶ DM k F} (h : aq b n ≫ φ = 0) (g) (hg : ee b n ≫ g = φ)
  : (dj b n).comp (.mk₀ (bD b φ h).1) (add_zero n) = (dj b n).comp (.mk₀ g) (add_zero n) := by
 rw [kG b ((bD b φ h).2.trans hg.symm)]
private lemma lb (m) : (∀ {q l} (e : m + (q + 1) = l) (β : Ext.{u} (gr b m) (DM k F) (q + 1)),
    (dj b m).comp β e = 0 -> β = 0) ∧ ∀ {q l} (e : m + q = l) (x : HH k F l), ∃ β : Ext.{u} (gr b
    m) (DM k F) q, (dj b m).comp β e = x := by
  induction m with
  | zero =>
    refine ⟨fun e β h => ?_, fun e x => ?_⟩ <;> cases (zero_add _).symm.trans e <;>
      dsimp only [gr, dj] at *
    · exact β.mk₀_id_comp.symm.trans h
    · exact ⟨x, x.mk₀_id_comp⟩
  | succ m ih =>
    have : Projective (iq b m).X₂ := projective_of_free Finsupp.basisSingleOne
    refine ⟨fun {q _} e β h => ?_, fun {q l} e x => ?_⟩
    · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₁ (gw b m) _ β rfl
        (ih.1 ((add_assoc m 1 (q + 1)).symm.trans e) _
          ((Ext.comp_assoc (dj b m) _ _ rfl rfl e).symm.trans h))
      rw [Ext.eq_zero_of_projective z]; exact Ext.comp_zero ..
    · have e' : m + (q + 1) = l := (by omega); obtain ⟨γ, hγ⟩ := ih.2 e' x
      exact (Ext.contravariant_sequence_exact₃ (gw b m) _ γ (Ext.eq_zero_of_projective _)
        (add_comm 1 q)).imp fun β h => (Ext.comp_assoc (dj b m) _ β rfl (add_comm 1 q) e).trans
          ((congrArg ((dj b m).comp · e') h).trans hγ)
private lemma lu {n} (f : BarCochain k F n) (hf : f ∈ barCocycles k F n) :
    (dj b n).comp (.mk₀ (bD b _ (eE b hf)).1) (add_zero n) = 0 ↔ f ∈ barCoboundaries k F n := by
  let d := bD b (pH b f) (eE b hf); rcases n with _ | m
  · exact ⟨fun e => by
      have h0 : d.1 = 0 := by
        dsimp only [gr, dj] at e ⊢
        exact (Ext.mk₀_eq_zero_iff ..).mp ((mk₀ _).mk₀_id_comp.symm.trans e)
      rw [barCoboundaries, Submodule.mem_bot, ← (cH b).1 f, ← d.2, h0, Limits.comp_zero]; rfl,
    by rintro rfl; rw [h9 b (eE b hf) 0 (Limits.comp_zero.trans (g3 (gl b 0)).symm),
         Ext.mk₀_zero]; exact (dj b 0).comp_zero _ _ _ rfl⟩
  · refine ⟨fun e => ?_, fun ⟨v, hv⟩ => ?_⟩
    · obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ (gw b m) _ _ (add_zero 1) ((lb b m).1
        (add_zero _) _ ((Ext.comp_assoc (dj b m) _ _ rfl (add_zero 1) (add_zero _)).symm.trans e))
      obtain ⟨u : dk b m ⟶ DM k F, rfl⟩ := (mk₀_bijective ..).2 β
      exact ⟨iY b u, (kn b m u).trans <| by rw [← jr, assoc,
        (mk₀_bijective ..).1 ((mk₀_comp_mk₀ (iD b m) u).symm.trans hβ), d.2, (cH b).1]⟩
    · subst hv; let h : (iq b m).X₂ ⟶ DM k F := pH b v
      exact (h9 b (eE b hf) ((iq b m).f ≫ h) ((assoc ..).symm.trans ((congrArg (· ≫ pH b v)
        (jr b m)).trans (j0 b m v)))).trans <| (Ext.comp_assoc (dj b m) _ _ rfl (add_zero 1)
        (add_zero (m + 1))).trans <| (congrArg ((dj b m).comp · (add_zero (m + 1))) <|
        (congrArg ((gw b m).extClass.comp · (add_zero 1)) (mk₀_comp_mk₀ (iq b m).f h).symm
          ).trans ((gw b m).extClass_comp_assoc (.mk₀ h))).trans
        ((dj b m).comp_zero _ _ _ (add_zero (m + 1)))
private lemma ll (n) (f : BarCochain k F n) :
  hochschildCoboundary k F (n + 1) (hochschildCoboundary k F n f) = 0 := by
 let B := Basis.ofVectorSpace k F; rw [← (cH B).1 f, kn, kn, ← assoc, j5, zero_comp]; rfl
private noncomputable def gm {r} (f : BarCochain k F r) (m) : dk b (r + m) ⟶ dk b m :=
 ofHom <| linearCombination _ fun v => tL k (f (b ∘ v ∘ .castAdd m)) • single (v ∘ .natAdd r) 1
private lemma kJ {r q} (f : BarCochain k F r) (g : BarCochain k F q) :
  gm b f q ≫ pH b g = pH b (barCup f g) := g3 fun _ => by
 change dF ((pH b g).hom (linearCombination _ _ _)) = dF _
 simp only [linearCombination_single, one_smul, (j8 b g ..).1, gl b]; rfl
private lemma k3 {r} (f : BarCochain k F r) (m) (v : Fin (r + m + 1) -> ι) :
  (gm b f m).hom ((aq b (r + m)).hom (single v 1)) =
   tL k (hochschildCoboundary k F r f fun i => b (v ⟨i.1, by omega⟩)) •
    single (tailTuple (v ∘ .natAdd r)) 1 +
   (-1 : ℤ) ^ r • (aq b m).hom ((gm b f (m + 1)).hom (single v 1)) := by
 let g (i : Fin (m + 1)) := v (.natAdd r i); let w (i : Fin (r + 1)) := b (v ⟨i.1, by omega⟩)
 have G u : (gm b f m).hom (gB b _ u) = tL k (f (u ∘ .castAdd m)) • gB b m (u ∘ .natAdd r) :=
  congr($(Basis.ext_multilinear (fun _ => b)
   (f := ((gm b f m).hom.restrictScalars k).compMultilinearMap (gB b _))
   (g := ((⟨⟨fun x => (ie b (tL k) x).compMultilinearMap (gB b m), fun _ _ => by
    ext; simp [ie, TensorProduct.add_tmul]⟩, fun _ _ => by ext; simp [ie]⟩ :
    F →ₗ[k] _).compMultilinearMap f).uncurrySum.domDomCongr finSumFinEquiv) fun _ => by
    change (gm b f m).hom (gB b _ (b ∘ _)) = tL (F := F) k _ • gB b m (b ∘ _)
    simp [hQ, gm]; rfl) u)
 let C {q} := contractTuple (α := F) (n := q)
 have H : (∀ a : Fin r, C (a.castAdd m) (b ∘ v) ∘ .castAdd m = C a w ∧
   C (a.castAdd m) (b ∘ v) ∘ .natAdd r = b ∘ tailTuple g) ∧ ∀ c : Fin m,
   C (c.natAdd r) (b ∘ v) ∘ .castAdd m = initTuple w ∧
   C (c.natAdd r) (b ∘ v) ∘ .natAdd r = C c (b ∘ g) := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> ext <;>
   dsimp [C, contractTuple, tailTuple, initTuple, w, g] <;> split_ifs <;> first | rfl | omega
 change (gm b f m).hom ((aq b _).hom _) =
  tL k (hochschildCoboundary k F r f w) • single (tailTuple g) 1 + _
 dsimp only [C] at H; rw [aq, ag]; simp only [ModuleCat.hom_ofHom,
  linearCombination_single, one_smul, map_add, map_sum, map_zsmul, map_smul, Fin.sum_univ_add, G,
  (H.1 _).1, (H.1 _).2, (H.2 _).1, (H.2 _).2, hQ]
 simp [-smul_single, -zsmul_eq_mul, gm, aq, add_smul, Finset.sum_smul, smul_add,
  Finset.smul_sum, smul_assoc (_ : ℤ) (_ : EA k F), smul_comm (_ : EA k F) (_ : ℤ), smul_smul,
  tmul_mul_tmul, ← pow_add, pow_succ (-1 : ℤ),
  show b ∘ v ∘ .castAdd (m + 1) = initTuple w from rfl,
  show b ∘ tailTuple v ∘ .castAdd m = tailTuple w from rfl,
  show b ∘ initTuple v ∘ .castAdd m = initTuple w from rfl,
  show tailTuple v ∘ .natAdd r = tailTuple g from rfl,
  show initTuple v ∘ .natAdd r = initTuple g from rfl, show v ∘ .natAdd r = g from rfl,
  show w 0 = b (v 0) from rfl,
  show w (.last r) = b (g 0) from congrArg (b ∘ v) (Fin.ext (add_zero r).symm),
  mul_comm (b (g 0))]; abel
private lemma kR {r s} (f : BarCochain k F r) (g : BarCochain k F s) : hochschildCoboundary k F (r
  + s) (barCup f g) = (barCup (hochschildCoboundary k F r f) g).domDomCongr (finCongr
  (Nat.add_right_comm r 1 s)) + (-1 : ℤ) ^ r • barCup f (hochschildCoboundary k F s g) :=
 let B := Basis.ofVectorSpace k F
 have ap {q} u z : (pH B u).hom ((aq B q).hom z) = _ := congr($(j0 B q u).hom z)
 have cp {q} u z : (pH B u).hom ((gm B f q).hom z) = _ := congr($(kJ B f u).hom z)
 Basis.ext_multilinear (fun _ => B) fun v => (gl B _ v).symm.trans <| (congrArg dF <|
  (ap ..).symm.trans <| (cp ..).symm.trans <| congrArg (pH B g).hom (k3 B f s v)).trans <| by
   simp only [map_add, map_zsmul, (j8 B g ..).1, gl B, ap, cp, _root_.add_apply,
    _root_.smul_apply, MultilinearMap.domDomCongr_apply, it]
   exact congrArg (· + _) (congrArg (_ * ·) <| congrArg g <| funext fun i =>
    congrArg (B ∘ v) (Fin.ext (Nat.add_right_comm r i.1 1)))
open GradedMonoid Submodule DirectSum
open LinearMap (mem_ker)
theorem barCup_cocycle {r s : ℕ} {f : BarCochain k F r} {g : BarCochain k F s}
  (hf : f ∈ barCocycles k F r) (hg : g ∈ barCocycles k F s) :
  barCup f g ∈ barCocycles k F (r + s) := by ext; simp [kR, it, mem_ker.mp hf, mem_ker.mp hg]
private lemma k7 {P : ∀ n, BarCochain k F n -> Prop} {a c} (e : a = c) {z} (h : P a z) :
  P c (z.domDomCongr (finCongr e)) := e ▸ h
lemma cpCb {r s : ℕ} {f : BarCochain k F r} {g : BarCochain k F s} :
    (f ∈ barCoboundaries k F r → g ∈ barCocycles k F s → barCup f g ∈ barCoboundaries k F _) ∧
    (f ∈ barCocycles k F r → g ∈ barCoboundaries k F s → barCup f g ∈ barCoboundaries k F _) :=
  have z0 (h : ∀ m, barCup f g m = 0) : barCup f g ∈ barCoboundaries k F _ :=
    (show barCup f g = 0 from MultilinearMap.ext h) ▸ zero_mem _
  ⟨fun hf hg => match r, f, hf with
    | 0, f, h => z0 fun _ => by simp [it, show f = 0 from h]
    | m + 1, _, ⟨u, rfl⟩ => let e := Nat.add_right_comm m 1 s
        k7 (P := fun n => (· ∈ barCoboundaries k F n)) e.symm (z := (barCup _ g).domDomCongr
          (finCongr e)) ⟨barCup u g, by ext; simp [kR, mem_ker.mp hg, it]⟩,
   fun hf hg => match s, g, hg with
    | 0, g, h => z0 fun _ => by rw [it, show g = 0 from h]; exact mul_zero _
    | _ + 1, _, ⟨v, rfl⟩ => ⟨(-1 : ℤ) ^ r • barCup f v, by
        ext; simp [kR, mem_ker.mp hf, it, ji]⟩⟩
/-- Bar cup. -/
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
private lemma kk {a c} (h : a = c) {u : BarCochain k F a} (hu) {v : BarCochain k F c} (hv)
  (e : ∀ m, u (m ∘ finCongr h) = v m) : mk a (barHHMk u hu) = mk c (barHHMk v hv) := by
 cases h; exact congrArg (mk a) (congrArg _ (Subtype.ext (MultilinearMap.ext e)))
variable (k F)
/-- Bar unit. -/
noncomputable instance instGOneBarHH : GOne (BarHH k F) :=
 ⟨barHHMk (barConst k F 1) (barConst_mem_cocycles 1)⟩
/-- Bar product. -/
noncomputable instance instGMulBarHH : GMul (BarHH k F) := ⟨fun a b => barHHCup a b⟩
lemma hLaw : let M := GradedMonoid (BarHH k F)
    (∀ a : M, 1 * a = a) ∧ (∀ a : M, a * 1 = a) ∧ ∀ a c d : M, a * c * d = a * (c * d) :=
  ⟨fun ⟨i, q⟩ => Quotient.induction_on _ q fun f => kk (zero_add i)
      (barCup_cocycle (barConst_mem_cocycles 1) f.2) f.2 fun m => (one_mul _).trans <| congrArg f.1
        <| funext fun _ => congrArg m (Fin.ext (Nat.zero_add _)),
   fun ⟨i, q⟩ => Quotient.induction_on _ q fun f => kk (add_zero i)
      (barCup_cocycle f.2 (barConst_mem_cocycles 1)) f.2 fun _ => mul_one _,
   fun ⟨i, a⟩ ⟨j, c⟩ ⟨l, d⟩ => by
      revert a c d; exact ind fun u => ind fun v => ind fun w =>
        kk (add_assoc i j l) (barCup_cocycle (barCup_cocycle u.2 v.2) w.2)
          (barCup_cocycle u.2 (barCup_cocycle v.2 w.2)) fun m => (mul_assoc ..).trans <|
            congrArg (fun x => _ * (_ * w.1 x)) <| funext fun _ =>
              congrArg m (Fin.ext (Nat.add_assoc i j _))⟩
/-- Bar graded ring. -/
noncomputable instance instGRingBarHH : GRing (BarHH k F) where
  mul_zero a := map_zero (barHHCup a); zero_mul c := congr($(map_zero barHHCup) c)
  mul_add a := map_add (barHHCup a); add_mul a c d := congr($(map_add barHHCup a c) d)
  one_mul := (hLaw k F).1; mul_one := (hLaw k F).2.1; mul_assoc := (hLaw k F).2.2
  natCast n := n • GOne.one; natCast_zero := zero_nsmul _; natCast_succ n := succ_nsmul _ n
  intCast z := z • GOne.one; intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n
/-- Bar group. -/
noncomputable instance instAddCommGroupBarHH (n : ℕ) : AddCommGroup (BarHH k F n) :=
 Quotient.addCommGroup _
/-- Bar `F`-algebra. -/
noncomputable instance instAlgebraBarHH : Algebra F (⨁ n : ℕ, BarHH k F n) :=
 let h := gSm F (A := BarHH k F) fun c _ _ a d =>
  ⟨congr($(map_smul barHHCup c a) d), map_smul (barHHCup a) c d⟩
 .ofModule (fun c x y => (h c x y).1) fun c x y => (h c x y).2
variable {k F}
private noncomputable def iU (n) : BarHH k F n →ₗ[F] HH k F n :=
  let d (f : barCocycles k F n) := bD b (pH b f.1) (eE b f.2); let φ : DM k F -> F := id
  liftQ _ ⟨⟨fun f => (dj b n).comp (.mk₀ (d f).1) (add_zero n), fun u v => by
    rw [h9 b (eE b (u + v).2) ((d u).1 + (d v).1) (by
      rw [comp_add, (d u).2, (d v).2]; exact g3 fun _ => by
        change φ _ + φ _ = φ _; simp only [φ, id, gl b]; rfl), Ext.mk₀_add, Ext.comp_add]⟩,
    fun c f => by
      dsimp only; rw [h9 b (eE b (c • f).2) (tL k c • (d f).1) (by
        rw [Linear.comp_smul, (d f).2]; exact g3 fun _ => by
          change c * 1 * φ _ = φ _; simp only [φ, id, mul_one, gl b]; rfl),
        Ext.mk₀_smul, Ext.comp_smul]; rfl⟩ fun f => (lu b f.1 f.2).mpr
private lemma lZ {r s} : ∀ (x : BarHH k F r) (y : BarHH k F s),
    iU b (r + s) (barHHCup x y) = (-1 : ℤ) ^ (r * s) • (iU b r x).comp (iU b s y) rfl :=
  ind fun f => ind fun g => by
    let p m := (-1 : ℤ) ^ (r * m); let G m := p m • gm b f.1 m
    have dc m : aq b (r + m) ≫ G m = G (m + 1) ≫ aq b m := g3 fun v => by
      simpa [G, p, smul_smul, ← pow_add, Nat.mul_succ, mem_ker.mp f.2] using
        congrArg (p m • ·) (k3 b f.1 m v)
    let α := iU b r (barHHMk f.1 f.2)
    let Φ m := bD b (G m ≫ ee b m) (by rw [← assoc, dc, assoc, lR, comp_zero])
    let rec hi : ∀ m, (dj b (r + m)).comp (.mk₀ (Φ m).1) (add_zero _) = α.comp (dj b m) rfl
      | 0 => by
        rw [dj, kG b (n := r) ((Φ 0).2.trans <| (zsmul_comp ..).trans <| (one_zsmul _).trans <|
          (kJ b f.1 (barConst k F 1)).trans <| (congrArg (pH b) (MultilinearMap.ext fun _ =>
            mul_one _)).trans (bD b _ (eE b f.2)).2.symm)]; exact α.comp_mk₀_id.symm
      | j + 1 => (Ext.comp_assoc (dj b (r + j)) _ _ rfl (add_zero 1) (add_zero _)).trans <|
        (congrArg ((dj b (r + j)).comp · rfl) ((gw b (r + j)).extClass_naturality (gw b j)
          ⟨(Φ (j + 1)).1, G j, (Φ j).1, kG b (n := r + (j + 1)) (by
            change ee b _ ≫ (Φ (j + 1)).1 ≫ iD b j = ee b (r + j + 1) ≫ iD b _ ≫ _
            rw [← assoc, (Φ (j + 1)).2, assoc, jr, ← dc, ← jr, assoc]), (Φ j).2.symm⟩)).trans <|
        (Ext.comp_assoc (dj b (r + j)) _ _ (add_zero _) (zero_add 1) rfl).symm.trans <|
        (congrArg (·.comp (gw b j).extClass rfl) (hi j)).trans
          (Ext.comp_assoc α (dj b j) _ rfl rfl rfl)
    let dg := bD b (pH b g.1) (eE b g.2)
    rw [show iU b (r + s) _ = _ from h9 b (eE b (barCup_cocycle f.2 g.2))
      (p s • ((Φ s).1 ≫ dg.1)) (by rw [comp_zsmul, ← assoc, (Φ s).2, assoc, zsmul_comp, ji, dg.2,
        kJ]), ← Int.cast_smul_eq_zsmul (EA k F) (p s) (_ ≫ _), Ext.mk₀_smul, Ext.comp_smul,
      Int.cast_smul_eq_zsmul, ← mk₀_comp_mk₀,
      ← Ext.comp_assoc (dj b (r + s)) _ _ (add_zero _) (zero_add 0) (add_zero _), hi s]
    exact congrArg (p s • ·) (Ext.comp_assoc α (dj b s) _ rfl (add_zero s) (add_zero _))
variable (k F)
theorem hEqv :
    ∃ (e : ∀ n, HH k F n ≃ₗ[F] BarHH k F n) (E : (⨁ n, HH k F n) ≃ₐ[F] ⨁ n, BarHH k F n),
      ∀ n x, E (of (HH k F) n x) = of (BarHH k F) n (e n x) := by
  let B := Basis.ofVectorSpace k F; let s n := (-1 : ℤ) ^ n.choose 2 • iU (F := F) B n
  let e n := LinearEquiv.ofBijective (s n) <|
    (Involutive.bijective (ji (M := HH k F n) _)).comp
      ⟨(injective_iff_map_eq_zero _).mpr <| ind fun f h =>
        (Quotient.mk_eq_zero _).mpr (show _ ∈ barCoboundaries .. from (lu B f.1 f.2).mp h),
       fun α => let ⟨γ, e1⟩ := (lb B n).2 (add_zero n) α; let ⟨g, e2⟩ := (mk₀_bijective ..).2 γ
         have hc : iY B (ee B n ≫ g) ∈ barCocycles k F n := by
           rw [barCocycles, mem_ker, kn, ← assoc, lR, zero_comp]; rfl
         ⟨barHHMk _ hc, (h9 B (eE B hc) g ((cH B).2 _).symm).trans (e2 ▸ e1)⟩⟩
  have es n x : s n x = e n x := rfl
  refine ⟨fun n => (e n).symm, (AlgEquiv.ofLinearEquiv ⟨lmap s, lmap fun n =>
    (e n).symm.toLinearMap,
    fun z => by induction z using DirectSum.induction_on <;> [simp; simp [es]; simp_all],
    fun z => by induction z using DirectSum.induction_on <;> [simp; simp [es]; simp_all]⟩
    ((lmap_lof (R := F) s 0 _).trans <| congrArg (of _ 0) <| (one_zsmul _).trans <| (h9 B
      (eE B (barConst_mem_cocycles 1)) (𝟙 _) (Category.comp_id _)).trans (mk₀ _).mk₀_id_comp)
    fun x y => ?_).symm, fun n => lmap_lof (R := F) _ n⟩
  have hk r q : (r + q).choose 2 + r * q = q.choose 2 + r.choose 2 + 2 * (r * q) := by
    induction q <;> [simp; (rw [← add_assoc]; simp [Nat.choose_succ_succ', Nat.mul_succ]; omega)]
  have lo n x : lmap s (of (BarHH k F) n x) = of (HH k F) n (s n x) := lmap_lof (R := F) s n x
  induction x using DirectSum.induction_on <;> [simp; (induction y using DirectSum.induction_on <;>
    [simp; (simp only [LinearEquiv.coe_mk, of_mul_of, lo, s, LinearMap.smul_apply, GMul.mul, lZ,
        ← Int.cast_smul_eq_zsmul (EA k F), Ext.smul_comp, Ext.comp_smul]; simp only
        [Int.cast_smul_eq_zsmul, smul_smul, ← pow_add, hk, pow_add (-1 : ℤ) (_ + _),
        (even_two_mul _).neg_one_pow, mul_one]); simp_all [mul_add]]); simp_all [add_mul]]
/-- `HH` and `BarHH` algebra isomorphism. -/
noncomputable def yonedaAlgebraEquivBarCohomology :
  (⨁ n : ℕ, HH k F n) ≃ₐ[F] (⨁ n : ℕ, BarHH k F n) := (hEqv k F).choose_spec.choose
/-- `HH^n` and `BarHH^n` linear isomorphism. -/
noncomputable def yonedaLinearEquivBarHH (n : ℕ) : HH k F n ≃ₗ[F] BarHH k F n := (hEqv k F).choose n
/-- Grading law. -/
theorem yonedaAlgebraEquivBarCohomology_of (n : ℕ) (x : HH k F n) :
  yonedaAlgebraEquivBarCohomology k F (of (HH k F) n x) =
   of (BarHH k F) n (yonedaLinearEquivBarHH k F n x) := (hEqv k F).choose_spec.choose_spec n x
open Fin
/-- Normalized bar. -/
theorem barHH_normalized_rep_and_exact :
    (∀ (n : ℕ) (f : BarCochain k F n), f ∈ barCocycles k F n →
      ∃ g : BarCochain k F n, g ∈ barCocycles k F n ∧ IsNormCochain k F n g ∧
        f - g ∈ barCoboundaries k F n) ∧
    (∀ (n : ℕ) (g : BarCochain k F n), IsNormCochain k F (n + 1) (hochschildCoboundary k F n g) →
      ∃ g' : BarCochain k F n, IsNormCochain k F n g' ∧
        hochschildCoboundary k F n g' = hochschildCoboundary k F n g) := by
  let δ := hochschildCoboundary k F; let J {m} (t : Fin (m + 1)) := t.insertNth (α := fun _ => F) 1
  let D {m} (t : Fin (m + 1)) (f : BarCochain k F (m + 1)) : BarCochain k F m :=
    gq (f ∘ J t) fun w l => ⟨f.toLinearMap (J t w) (t.succAbove l), fun _ => congrArg f <|
      funext <| t.succAboveCases (by simp [J]) fun j => by
        by_cases e : j = l <;> simp [J, e, succAbove_right_injective.eq_iff]⟩
  let rec K : ∀ {m} (t : Fin (m + 1)) f, ju (t.1 + 1) (δ _ f) → ju t.1 f →
      ju (t.1 + 1) (f - (-1 : ℤ) ^ t.1 • δ m (D t f))
    | _, ⟨0, _⟩, f, d, _, v, i, c, u => by
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp c)
      simpa [δ, u, show D 0 f = f.curryLeft 1 by ext; simp [D, J, gq]]
        using (lM f 1 v).symm.trans (d _ 0 Nat.one_pos rfl)
    | _ + 1, ⟨p + 1, o⟩, f, d, q, v, i, c, u => by
      let t : Fin _ := ⟨p, Nat.lt_of_succ_lt_succ o⟩; let x := v 0
      have E : Fin.cons x (Fin.tail v) = v := cons_self_tail v
      dsimp only at c; change f v - (-1 : ℤ) ^ (p + 1) • δ _ (D t.succ f) v = 0
      rw [← E, kq p (g := D t.succ f) (fun _ r s h => q _ (t.succ.succAbove r)
        (by rwa [t.succ.succAbove_of_castSucc_lt _ (lt_def.mpr s)]) (by simpa [J] using h)) x _ i
        (by omega) (E.symm ▸ u)]
      rcases eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩; · simpa [E] using q v 0 p.succ_pos u
      simpa [x, pow_succ (-1 : ℤ) p, neg_zsmul, show (D t.succ f).curryLeft x = D t (f.curryLeft x)
        by ext; exact congrArg f (funext (cases rfl fun _ => by simp [J]))] using K t
        (f.curryLeft x) (fun z a s h => by
          simpa [δ, kq p q x z a.succ s h] using d (Fin.cons x z) a.succ (Nat.succ_lt_succ s) h)
        (fun _ _ s => q (Fin.cons x _) (succ _) (Nat.succ_lt_succ s)) (Fin.tail v) j
        (Nat.lt_of_succ_lt_succ c) u
  let rec R : ∀ {n} t, t ≤ n → ∀ f, IsNormCochain k F _ (δ n f) →
      ∃ g, ju t g ∧ f - g ∈ barCoboundaries k F n ∧ δ n g = δ n f
    | _, 0, _, f, _ => ⟨f, fun _ _ h => by omega, by simp, rfl⟩
    | 0, _ + 1, h, _, _ => by omega
    | _ + 1, t + 1, h, f, d => let ⟨g, q, w, e⟩ := R t (by omega) f d
      ⟨_, K ⟨t, h⟩ g (fun z a _ => e ▸ d z a) q,
        by simpa [sub_sub_eq_add_sub, add_sub_right_comm] using add_mem w ⟨_, map_zsmul ..⟩,
        by simp [δ, ll, e]⟩
  exact ⟨fun n f h => let ⟨g, q, w, e⟩ := R n le_rfl f fun v _ _ => congr($(h) v)
      ⟨g, e.trans h, fun v i => q v i i.2, w⟩,
    fun n g h => (R n le_rfl g h).imp fun _ ⟨q, _, e⟩ => ⟨fun v i => q v i i.2, e⟩⟩
end
section
open Submodule Finsupp LinearMap
open List (ofFn ofFn_succ)
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F]
/-- Bar chains. -/
abbrev NormChain (_b : Basis (Option ι) k F) (n : ℕ) : Type u := (Fin n → ι) →₀ F
variable (b : Basis (Option ι) k F)
noncomputable def normProj : F →ₗ[k] (ι →₀ k) :=
 (lcomapDomain some (Option.some_injective _)).comp b.repr.toLinearMap
private lemma dT : normProj b (b none) = 0 := by ext; simp [normProj]
private lemma bW (hb : b none = 1) : normProj b 1 = 0 := hb ▸ dT b
private lemma a3 (i : ι) : normProj b (b (some i)) = single i 1 := by
 classical ext; simp [normProj]
private lemma kC (hb : b none = 1) {n} {f g : BarCochain k F n} (hf : IsNormCochain k F n f)
  (hg : IsNormCochain k F n g)
  (h : ∀ u : Fin n -> ι, f (fun t => b (some (u t))) = g fun t => b (some (u t))) : f = g :=
 Basis.ext_multilinear (fun _ => b) fun v => by
 by_cases hn : ∃ i, v i = none; · obtain ⟨i, e⟩ := hn; rw [hf _ i (e ▸ hb), hg _ i (e ▸ hb)]
 choose u hu using fun t => Option.ne_none_iff_exists'.mp (hn ⟨t, ·⟩); simpa [← hu] using h u
/-- Multilinear chain. -/
noncomputable def normChainGen (n : ℕ) (c : F) (v : Fin n → F) : NormChain b n :=
 c • (piFinsupp (fun t => normProj b (v t))).mapRange (algebraMap k F) (map_zero _)
private lemma bu (hb : b none = 1) (n : ℕ) (c : F) (v : Fin n -> F)
  (i : Fin n) (hvi : v i = 1) : normChainGen b n c v = 0 :=
 smul_eq_zero_of_right c (lH (R := F) (bW b hb) v i hvi)
/-- Chain boundary. -/
noncomputable def normDiff (n : ℕ) : NormChain b (n + 1) →ₗ[F] NormChain b n :=
 linearCombination F fun u => single (tailTuple u) (b (some (u 0))) + (∑ j : Fin n,
  (-1 : ℤ) ^ (j.1 + 1) • normChainGen b n 1 (contractTuple j fun t => b (some (u t)))) +
  (-1 : ℤ) ^ (n + 1) • single (initTuple u) (b (some (u (Fin.last n))))
/-- Chain pairing. -/
noncomputable def normPair (n : ℕ) (f : BarCochain k F n) : Module.Dual F (NormChain b n) :=
 linearCombination F fun u => f fun t => b (some (u t))
private lemma ak (n : ℕ) (f : BarCochain k F n) (u : Fin n -> ι) (c : F) :
  normPair b n f (single u c) = c * f (fun t => b (some (u t))) := by
 rw [← smul_single_one u c, map_smul]; simp [normPair]
private noncomputable def kf (n) : BarCochain k F n →ₗ[F] Module.Dual F (NormChain b n) :=
  let p := normPair b n
  ⟨⟨p, fun f g => ext <| dR _ (p f + p g) fun _ => by simp [p, ak, mul_add]⟩,
   fun r f => ext <| dR _ (r • p f) fun _ => by simp [p, ak, mul_left_comm]⟩
private noncomputable def a4 (n : ℕ) (φ : (Fin n -> ι) -> F) : BarCochain k F n :=
 ((linearCombination F φ).restrictScalars k).compMultilinearMap (eZ F (normProj b) n)
private lemma aT (hb : b none = 1) (n : ℕ) (φ : (Fin n -> ι) -> F) :
  IsNormCochain k F n (a4 b n φ) := fun v i h => by
 simp [a4, lH (bW b hb) v i h]
private lemma a5 (n : ℕ) (φ : (Fin n -> ι) -> F) (u : Fin n -> ι) :
  a4 b n φ (fun t => b (some (u t))) = φ u := by
 simpa [a4, Function.comp_def] using
  congrArg (linearCombination F φ) (kW (R := F) (a3 b) u)
private lemma aH (hb : b none = 1) {n : ℕ} {f : BarCochain k F n}
  (hf : IsNormCochain k F n f) (c : F) (v : Fin n -> F) :
  normPair b n f (normChainGen b n c v) = c * f v :=
 (map_smul (normPair b n f) c _).trans <| congrArg (c * ·) congr($(kC b hb
  (aT b hb n _) hf (a5 b n _)) v)
private theorem af (hb : b none = 1) {n : ℕ} {f : BarCochain k F n}
  (hf : IsNormCochain k F n f) (z : NormChain b (n + 1)) :
  normPair b (n + 1) (hochschildCoboundary k F n f) z = normPair b n f (normDiff b n z) :=
 dR _ ((normPair b n f).comp _) (fun _ => by
  simp [ak, ag, normDiff, aH b hb hf,
   mul_assoc]; rfl) z
private lemma aI (hb : b none = 1) {n : ℕ} {x y : NormChain b n}
  (h : ∀ f : BarCochain k F n, IsNormCochain k F n f -> normPair b n f x = normPair b n f y) :
  x = y := Finsupp.ext fun u => by
 classical
 have e := dR (normPair b n (a4 b n (if · = u then 1 else 0))) (lapply u) fun _ =>
  by simp [ak, a5, Finsupp.single_apply]
 exact (e x).symm.trans ((h _ (aT b hb n _)).trans (e y))
private theorem be (hb : b none = 1) : normDiff b 0 = 0 := ext fun z =>
 aI b hb fun _ hf => (af b hb hf z).symm.trans <| dR _ 0
  (fun u => by let w t := b (some (u t)); simp [ak, ag,
   elim (tailTuple w) (initTuple w), w]) z
private theorem cl (hb : b none = 1) (n : ℕ) :
  (normDiff b n).comp (normDiff b (n + 1)) = 0 := ext fun z =>
 aI b hb fun _ hf => by
  rw [LinearMap.comp_apply, ← af b hb hf, ← af b hb
   (ao hf), ll]; simp [normPair, linearCombination_apply]
/-- Chain cycles. -/
noncomputable def normCycles : (n : ℕ) → Submodule F (NormChain b n)
  | 0 => ⊤ | n + 1 => ker (normDiff b n)
/-- Chain boundaries. -/
noncomputable def normBoundaries (n : ℕ) : Submodule F (normCycles b n) :=
 (range (normDiff b n)).comap (normCycles b n).subtype
/-- Cycle group. -/
noncomputable instance instAddCommGroupNormCycles (n : ℕ) : AddCommGroup (normCycles b n) :=
 @Submodule.addCommGroup F (NormChain b n) _ Finsupp.instAddCommGroup _ _
/-- Chain homology. -/
noncomputable abbrev NormHH (n : ℕ) : Type u := normCycles b n ⧸ normBoundaries b n
private lemma lQ (hb : b none = 1) {n f g} (hf : IsNormCochain k F n f)
  (hg : IsNormCochain k F n g) (h : f - g ∈ barCoboundaries k F n) (z : normCycles b n) :
  normPair b n f z.1 = normPair b n g z.1 := eq_of_sub_eq_zero <| by
 change (kf b n f - kf b n g) z.1 = 0; rw [← map_sub]
 rcases n with _ | m; · simp [show f - g = 0 from h]
 obtain ⟨u₀, hu⟩ := h; obtain ⟨u, un, du⟩ := (barHH_normalized_rep_and_exact k F).2 m u₀
  fun v i e => by simp [hu, hf v i e, hg v i e]
 simpa [kf, ← hu, ← du, mem_ker.mp z.2] using af b hb un z.1
lemma nLaw (hb : b none = 1) (n : ℕ) :
    let nr := (barHH_normalized_rep_and_exact k F).1 n
    let μ (f : barCocycles k F n) :=
      (normPair b n (nr f.1 f.2).choose).comp (normCycles b n).subtype
    (∀ f, normBoundaries b n ≤ ker (μ f)) ∧ (∀ a c, μ (a + c) = μ a + μ c) ∧
    (∀ (r : F) f, μ (r • f) = r • μ f) ∧ ∀ f, f.1 ∈ barCoboundaries k F n → μ f = 0 := by
  intro nr μ; have sp (f : barCocycles k F n) := (nr f.1 f.2).choose_spec
  have eq f g hg (h : f.1 - g ∈ barCoboundaries k F n) :
      μ f = (kf b n g).comp (normCycles b n).subtype :=
    ext (lQ b hb (sp f).2.1 hg (by simpa using sub_mem h (sp f).2.2))
  exact ⟨fun f _ ⟨w, e⟩ => by
      change normPair b n _ _ = 0; rw [← e, ← af b hb (sp f).2.1,
        mem_ker.mp (sp f).1]; simp [normPair, linearCombination_apply],
    fun a c => by rw [eq _ _ (fun _ i e => by simp [_root_.add_apply, (sp _).2.1 _ i e])
      (add_sub_add_comm a.1 c.1 _ _ ▸ add_mem (sp a).2.2 (sp c).2.2), map_add]; rfl,
    fun r f => by rw [eq _ _ (fun _ i e => by simp [_root_.smul_apply, (sp f).2.1 _ i e])
      (smul_sub r f.1 _ ▸ smul_mem _ r (sp f).2.2), map_smul]; rfl,
    fun f h => by rw [eq f 0 (fun _ _ _ => rfl) (by simpa using h), map_zero, LinearMap.zero_comp]⟩
noncomputable def barHHToDualNormHH (hb : b none = 1) (n : ℕ) :
  BarHH k F n →ₗ[F] Module.Dual F (NormHH b n) :=
 let L := nLaw b hb n
 liftQ _ ⟨⟨fun f => liftQ _ ((normPair b n
  ((barHH_normalized_rep_and_exact k F).1 n f.1 f.2).choose).comp (normCycles b n).subtype)
  (L.1 f), fun a c => ext <| ind fun z => congr($(L.2.1 a c) z)⟩,
  fun r f => ext <| ind fun z => congr($(L.2.2.1 r f) z)⟩
  fun f h => ext <| ind fun z => congr($(L.2.2.2 f h) z)
private lemma iP (hb : b none = 1) {n f} (hf : f ∈ barCocycles k F n)
    (fn : IsNormCochain k F n f) (z : normCycles b n) :
    barHHToDualNormHH b hb n (barHHMk f hf) (Submodule.Quotient.mk z) = normPair b n f z.1 :=
  let ⟨_, gn, ge⟩ := ((barHH_normalized_rep_and_exact k F).1 n f hf).choose_spec
  lQ b hb gn fn (by simpa using neg_mem ge) z
def barCupPow {d : ℕ} (f : BarCochain k F d) : (m : ℕ) → BarCochain k F (d * m)
  | 0 => barConst k F 1
  | m + 1 => (barCup f (barCupPow f m)).domDomCongr
      (finCongr ((add_comm d _).trans (Nat.mul_succ d m).symm))
/-- Symmetric cochain. -/
def IsSymmetricTwoCochain (β : BarCochain k F 2) : Prop := ∀ x y : F, β ![x, y] = β ![y, x]
noncomputable def normChainCast {m n : ℕ} (h : m = n) : NormChain b m ≃ₗ[F] NormChain b n :=
 Finsupp.domLCongr (.arrowCongr (finCongr h) (.refl ι))
private lemma ax {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
  (z : NormChain b m₁) : normChainCast b h₂ (normChainCast b h₁ z) =
   normChainCast b (h₁.trans h₂) z := by cases h₁; cases h₂; simp [normChainCast]
private lemma aa {m : ℕ} {h : m = m} (z : NormChain b m) :
  normChainCast b h z = z := by simp [normChainCast]
noncomputable def normCons (n : ℕ) (a : ι) : NormChain b n →ₗ[F] NormChain b (n + 1) :=
 linearCombination F fun u => single (@Fin.cons n (fun _ => ι) a u) 1
private lemma a7 (n : ℕ) (a : ι) (u : Fin n -> ι) (c : F) :
  normCons b n a (single u c) = single (@Fin.cons n (fun _ => ι) a u) c := by
 rw [← smul_single_one u c, map_smul]; simp [normCons]
private lemma dV {m n : ℕ} (h : m = n) (a : ι) (z : NormChain b m) :
  normCons b n a (normChainCast b h z) =
   normChainCast b (congrArg (· + 1) h) (normCons b m a z) := by cases h; simp [normChainCast]
private noncomputable def ah (n : ℕ) (x : F) : NormChain b n →ₗ[F] NormChain b (n + 1) :=
 (normProj b x).sum fun i c => algebraMap k F c • normCons b n i
/-- Chain shuffle. -/
noncomputable def normShuf : (r s : ℕ) → NormChain b r →ₗ[F] NormChain b s →ₗ[F] NormChain b (r + s)
  | 0, s => linearCombination F fun _ => (normChainCast b (zero_add s).symm).toLinearMap
  | _ + 1, 0 => .flip (linearCombination F fun _ => .id)
  | r + 1, s + 1 => linearCombination F fun u => linearCombination F fun w =>
      normChainCast b (Nat.add_right_comm r 1 (s + 1)).symm (normCons b (r + s + 1) (u 0)
        (normShuf r (s + 1) (single (tailTuple u) 1) (single w 1)) + (-1 : ℤ) ^ (r + 1) •
        normCons b (r + s + 1) (w 0) (normChainCast b (Nat.add_right_comm r 1 s)
          (normShuf (r + 1) s (single u 1) (single (tailTuple w) 1))))
  termination_by r s => r + s
private lemma am (s : ℕ) (z : NormChain b s) :
  normShuf b 0 s (single elim0 1) z = normChainCast b (zero_add s).symm z := by
 simp [normShuf]
private lemma ay (r : ℕ) (z : NormChain b r) :
  normShuf b r 0 z (single elim0 1) = z := by
 rcases r with _ | r; · exact dR ((normShuf b 0 0).flip _) .id (fun u => by
  simpa [elim u elim0, aa] using am b 0 _) z
 simp [normShuf]
noncomputable def normDiffExt : (r : ℕ) → NormChain b r →ₗ[F] NormChain b (r - 1)
  | 0 | 1 => 0 | n + 2 => normDiff b (n + 1)
private lemma aL (hb : b none = 1) (n : ℕ) (z : NormChain b (n + 1)) :
  normDiffExt b (n + 1) z = normDiff b n z := by
 cases n <;> [simp [normDiffExt, be b hb]; rfl]
private noncomputable def bI (a : ι) := lmapDomain F F (a :: ·)
private lemma dX (a : ι) (l) : single (a :: l) (1 : F) = bI a (single l 1) :=
 mapDomain_single.symm
private noncomputable def d8 := linearCombination F fun l : List ι => (-1 : ℤ) ^ l.length •
 single l (1 : F)
private lemma fc (l : List ι) : d8 (F := F) (single l 1) = (-1 : ℤ) ^ l.length • single l 1 := by
 simp [d8]
private lemma h5 (a) (z : List ι →₀ F) : d8 (bI a z) = -bI a (d8 z) :=
 dR (d8.comp _) (-((bI (F := F) a).comp d8))
  (fun _ => by simp [bI, fc, pow_succ (-1 : ℤ)]) z
private noncomputable def eo : List ι -> List ι -> List ι →₀ F
  | [], m => single m 1 | l, [] => single l 1
  | a :: l, c :: m => bI a (eo l (c :: m)) + (-1 : ℤ) ^ (l.length + 1) • bI c (eo (a :: l) m)
private noncomputable def bp := linearCombination F fun l : List ι =>
 linearCombination F (eo (F := F) l)
private lemma e7 (x : List ι →₀ F) : bp (single [] 1) x = x ∧ bp x (single [] 1) = x :=
  ⟨dR (bp _) .id (fun _ => by simp [bp, eo]) x,
   dR (bp.flip _) .id (fun l => by cases l <;> simp [bp, eo]) x⟩
private lemma h8 (a c) (x y : List ι →₀ F) :
  bp (bI a x) (bI c y) = bI a (bp x (bI c y)) - bI c (bp (bI a (d8 x)) y) :=
 let _ : AddCommGroup ((List ι →₀ F) →ₗ[F] List ι →₀ F) := LinearMap.addCommGroup
 i9 (bp.compl₁₂ (bI a) (bI c)) ((bp.compl₁₂ .id (bI c)).compr₂ (bI a) -
  (bp.compl₁₂ ((bI a).comp d8) .id).compr₂ (bI c)) (fun _ _ => by
  dsimp; simp only [fc, map_zsmul, ← dX, bp, linearCombination_single, one_smul, eo,
   LinearMap.smul_apply, pow_succ (-1 : ℤ), mul_neg, mul_one, neg_zsmul, sub_eq_add_neg]) x y
private lemma kg (x y z : List ι →₀ F) : bp (bp x y) z = bp x (bp y z) := by
  let S := d8 (F := F) (ι := ι); let s (l : List ι) := single (M := F) l 1
  let rec W : ∀ l m, S (eo l m) = (-1 : ℤ) ^ (l.length + m.length) • eo l m
    | [], _ | _ :: _, [] => by simp [S, eo, fc]
    | a :: l, c :: m => by
      simp [S, eo, h5, W l (c :: m), W (a :: l) m, Nat.add_right_comm l.length 1, ← add_assoc,
        pow_succ (-1 : ℤ) (_ + 1), smul_add, smul_comm ((-1 : ℤ) ^ (l.length + 1))]
  have L u v : S (bp u v) = bp (S u) (S v) := i9 (bp.compr₂ S) (bp.compl₁₂ S S) (fun _ _ => by
    dsimp; simp only [S, fc, map_zsmul, LinearMap.smul_apply, bp, linearCombination_single,
      one_smul, W, smul_smul, ← pow_add, add_comm]) u v
  let rec G : ∀ l m n, bp (bp (s l) (s m)) (s n) = bp (s l) (bp (s m) (s n))
    | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [s, (e7 _).1, (e7 _).2]
    | a :: l, c :: m, e :: n => by
      have p := G l (c :: m) (e :: n); have q := G (a :: l) m (e :: n)
      have r := G (a :: l) (c :: m) n; dsimp only [S] at L
      simp only [s, dX a, dX c, dX e, h8, map_sub, LinearMap.sub_apply, L, h5, fc l, fc m,
        map_zsmul, LinearMap.smul_apply, map_neg, LinearMap.neg_apply, sub_neg_eq_add] at p q r ⊢
      simp [p, q, ← r, smul_sub, smul_comm ((-1 : ℤ) ^ l.length) ((-1 : ℤ) ^ m.length), ji]; abel
  exact i9 (bp.compr₂ (bp.flip z)) (bp.compl₁₂ .id (bp.flip z))
    (fun l m => dR _ ((bp _).comp _) (G l m) z) x y
private noncomputable def eR (x : F) := (normProj b x).sum fun i c =>
 algebraMap k F c • bI (F := F) i
private lemma lJ (p q : F) (x y) :
    bp (eR b p x) (eR b q y) = eR b p (bp x (eR b q y)) - eR b q (bp (eR b p (d8 x)) y) :=
  by simpa [eR, Finsupp.sum, h8, smul_sub, Finset.smul_sum] using Finset.sum_comm.trans <|
       Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm (_ : k) (_ : k) _
private lemma lD (c) : eR (F := F) b (b (some c)) = bI c := by simp [eR, a3]
private noncomputable def lB (p q : F) := p • eR (F := F) b q - eR b (p * q) + q • eR b p
private lemma kp (p q) : lB (F := F) b p q = lB b q p := by ext; simp [lB, mul_comm]; abel
private lemma kV (p q : F) (c x y) :
  bp (lB b p q x) (bI c y) = lB b p q (bp x (bI c y)) - bI c (bp (lB b p q (d8 x)) y) ∧
  bp (bI c x) (lB b p q y) = bI c (bp x (lB b p q y)) - lB b p q (bp (bI c (d8 x)) y) := by
 simp only [lB, ← lD b, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add,
  map_sub, map_smul, lJ, smul_sub]; exact ⟨by abel, by abel⟩
private noncomputable def fF : List ι -> List ι →₀ F
  | [] | [_] => 0
  | a :: d :: l => lB b (b (some a)) (b (some d)) (single l 1) - bI a (fF (d :: l))
private noncomputable def dw := linearCombination F (fF b)
private noncomputable def hK (a : ι) := linearCombination F fun
  | [] => 0 | d :: l => lB (F := F) b (b (some a)) (b (some d)) (single l 1)
private lemma ig (a d z) : hK b a (bI d z) = lB b (b (some a)) (b (some d)) z :=
 dR ((hK b a).comp _) _ (fun _ => by simp [hK, ← dX]) z
private lemma iI (a z) : dw b (bI a z) = hK b a z - bI a (dw b z) :=
 dR ((dw b).comp _) (hK b a - (bI a).comp (dw b))
  (fun l => by cases l <;> simp [dw, fF, hK, ← dX]) z
private lemma lN (x y) : dw b (bp x y) = bp (dw b x) y + bp (d8 x) (dw b y) := by
  let s (l : List ι) := single (M := F) l 1; let d := dw (F := F) b; let L := hK (F := F) b
  let S := d8 (F := F) (ι := ι); let B a c := lB (F := F) b (b (some a)) (b (some c))
  let rec w : ∀ q, S (d (s q)) = -d (S (s q))
    | [] | [_] => by simp [S, d, s, dw, fF, fc]
    | a :: e :: q => by
      rw [show s (a :: e :: q) = _ from dX a _, iI, map_sub, h5, w (e :: q)]
      simp [S, d, s, dX e, h5, iI, ig, lB, eR, Finsupp.sum]; abel
  have l0 a : L a (s []) = 0 := by simp [L, hK, s]
  have P a c l v : L a (bp (s l) (bI c v)) =
      bp (L a (s l)) (bI c v) - bI c (bp (L a (S (s l))) v) + B a c (bp (S (s l)) v) := by
    cases l <;> [simp [S, s, L, B, (e7 _).1, fc, ig, l0];
      (simp [S, s, L, B, dX _, h8, ig, h5, (kV ..).1]; abel)]
  have Q a c u m : L c (bp (bI a u) (s m)) =
      bp (bI a u) (L c (s m)) - bI a (bp u (L c (s m))) + B a c (bp u (s m)) := by
    cases m <;> [simp [s, L, B, (e7 _).2, ig, l0, kp b (b (some c))];
      (simp [s, L, B, dX _, h8, ig, (kV ..).2, kp b (b (some c))]; abel)]
  let rec H : ∀ l m, d (bp (s l) (s m)) = bp (d (s l)) (s m) + bp (S (s l)) (d (s m))
    | [], _ | _ :: _, [] => by simp [S, d, s, (e7 _).1, (e7 _).2, dw, fF, fc]
    | a :: l, c :: m => by
      have p := H l (c :: m); have q := H (a :: l) m; dsimp only [S, s, d] at p q w ⊢
      rw [dX c] at p; rw [dX a, dX c, h8, map_sub, iI, iI, p, P, Q]
      simp only [S, s, L, dX a, iI, h5, fc l, map_neg, map_zsmul, LinearMap.neg_apply,
        LinearMap.smul_apply] at q ⊢
      simp only [q, h8, w l, fc l, map_add, map_sub, map_neg, map_zsmul, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, smul_add, smul_sub, smul_neg, ji]; abel
  exact i9 (bp.compr₂ d) (bp.compl₁₂ d .id + bp.compl₁₂ S d) H x y
private noncomputable def cu {n} : NormChain b n →ₗ[F] List ι →₀ F := lmapDomain F F ofFn
private lemma e8 {n} (u : Fin n -> ι) : cu b (single u 1) = single (ofFn u) 1 := mapDomain_single
private lemma iZ {n} : Function.Injective (cu (b := b) (n := n)) :=
 mapDomain_injective List.ofFn_injective
private lemma lT {n} (z : NormChain b n) : d8 (cu b z) = (-1 : ℤ) ^ n • cu b z :=
 dR (d8.comp _) ((-1 : ℤ) ^ n • cu b) (fun _ => by simp [e8, fc]) z
private lemma fH {m n} (h : m = n) (z) : cu b (normChainCast b h z) = cu b z := by
 cases h; simp [normChainCast]
private lemma kF {n} (a z) : cu b (normCons b n a z) = bI a (cu b z) :=
 dR ((cu b).comp _) ((bI a).comp _)
  (fun _ => by simp [a7, e8, ofFn_succ, ← dX]) z
private lemma lk {n} (p w) : cu b (ah b n p w) = eR b p (cu b w) := by
 simp [ah, eR, Finsupp.sum, kF]
private lemma k9 {r s} (x : NormChain b r) (y : NormChain b s) :
    bp (cu b y) (cu b x) = (-1 : ℤ) ^ (r * s) • bp (cu b x) (cu b y) :=
  let rec cm : ∀ l m : List ι, eo (F := F) m l = (-1 : ℤ) ^ (l.length * m.length) • eo l m
    | [], m => by cases m <;> simp [eo] | _ :: _, [] => by simp [eo]
    | a :: l, c :: m => by
      rw [eo, cm (a :: l) m, cm l (c :: m), map_zsmul, map_zsmul, add_comm]; conv_rhs => rw [eo]
      simp only [List.length_cons, smul_add, smul_smul, ← pow_add]
      exact congrArg₂ _ (by congr 2; ring) (congrArg (· • _) <| by
        rw [Nat.mul_succ, add_assoc, ← two_mul, pow_add, (even_two_mul _).neg_one_pow, mul_one])
  i9 (bp.flip.compl₁₂ (cu b) (cu b)) ((-1 : ℤ) ^ (r * s) • bp.compl₁₂ (cu b) (cu b))
    (fun u _ => by simp [e8, bp, cm (ofFn u)]) x y
private lemma fG (r s) (x : NormChain b r) (y : NormChain b s) :
    cu b (normShuf b r s x y) = bp (cu b x) (cu b y) :=
  let T {n} := cu (b := b) (n := n)
  i9 ((normShuf b r s).compr₂ T) (bp.compl₁₂ T T) (match r, s with
    | 0, _ => fun u _ => by
        simp [T, elim u elim0, am, fH, e8, (e7 _).1]
    | _ + 1, 0 => fun _ w => by
        simp [T, elim w elim0, ay, e8, (e7 _).2]
    | r + 1, s + 1 => fun _ _ => by
        dsimp [T]; rw [normShuf.eq_def]; simp [fH, show T (n := r + (s + 1) + 1) =
          T (n := r + s + 1 + 1) from rfl, kF, show T (n := r + s + 1) = T (n := r + (s + 1)) from
          rfl, fG r (s + 1), fG (r + 1) s, T, e8, bp, ofFn_succ, eo]; rfl) x y
private lemma bs (r s : ℕ) (p q : F) (x : NormChain b r) (y : NormChain b s) :
    normChainCast b (by omega : (r + 1) + (s + 1) = r + s + 2)
      (normShuf b (r + 1) (s + 1) (ah b r p x) (ah b s q y)) =
      ah b (r + s + 1) p (normShuf b r (s + 1) x (ah b s q y)) +
      (-1 : ℤ) ^ (r + 1) • ah b (r + s + 1) q (normChainCast b
        (by omega : (r + 1) + s = r + s + 1) (normShuf b (r + 1) s (ah b r p x) y)) :=
  iZ b <| by
    simp only [map_add, map_zsmul, fH, lk, show cu (n := r + s + 1) b =
      cu (n := r + (s + 1)) b from rfl, fG, lJ, lT, LinearMap.smul_apply,
      pow_succ (-1 : ℤ) r, mul_neg, mul_one, neg_zsmul, map_neg, sub_eq_add_neg]
private lemma cB (r s : ℕ) (a c : ι) (x : NormChain b r) (y : NormChain b s) :
    normChainCast b (by omega : (r + 1) + (s + 1) = r + s + 2)
      (normShuf b (r + 1) (s + 1) (normCons b r a x) (normCons b s c y)) =
      normCons b (r + s + 1) a (normShuf b r (s + 1) x (normCons b s c y)) + (-1 : ℤ) ^ (r + 1) •
      normCons b (r + s + 1) c (normChainCast b (by omega : (r + 1) + s = r + s + 1)
        (normShuf b (r + 1) s (normCons b r a x) y)) := by
  simpa [ah, a3] using bs b r s (b (some a)) (b (some c)) x y
private lemma iF (r) (z : NormChain b r) : cu b (normDiffExt b r z) = dw b (cu b z) := by
  have gc {m} p (w : Fin m -> F) :
      normChainGen b _ 1 (Fin.cons p w) = ah b m p (normChainGen b m 1 w) := by
    have ce i (u : Fin m → ι) (q : Fin (m + 1) → ι) : Fin.cons i u = q ↔ i = q 0 ∧ u = Fin.tail q :=
      ⟨fun e => ⟨congrFun e 0, by simp [← e]⟩, fun ⟨a, c⟩ => by simp [a, c]⟩
    classical ext q; simp only [normChainGen, one_smul, ah, normCons, Finsupp.sum,
      LinearMap.sum_apply, LinearMap.smul_apply, linearCombination_apply, finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, ce, ite_and, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', mem_support_iff]
    split_ifs <;> simp_all [aj, Fin.prod_univ_succ, Fin.tail]
  let rec hd : ∀ m (u : Fin (m + 1) -> ι), cu b (normDiff b m (single u 1)) = fF b (ofFn u)
    | 0, u => by simp [normDiff, fF, elim (tailTuple u) (initTuple u)]
    | m + 1, u => by
      have ts {q} (x : Fin q -> ι) c : cu b (single x c) = single (ofFn x) (c : F) :=
        mapDomain_single
      let t := tailTuple u; let s i := b (some i)
      have et : ofFn t = u 1 :: ofFn (tailTuple t) := ofFn_succ
      rw [ofFn_succ, show (ofFn fun i => u i.succ) = _ from et, fF, ← et, ← hd m t]
      simp [normDiff, Fin.sum_univ_succ, show (fun i => b (some (u i))) = Fin.cons (s (u 0))
          fun i => s (t i) from funext (Fin.cases rfl fun _ => rfl), s, (i8 ..).1, (i8 ..).2,
        gc, show normChainGen b m 1 (tailTuple fun i => b (some (t i))) = single (tailTuple t) 1
          from (one_smul ..).trans (kW (a3 b) _), pow_succ (-1 : ℤ), ← Fin.succ_last,
        lk, lB, lD b, ts, ofFn_succ, show t 0 = u 1 from rfl, show tailTuple u 0 = u 1 from rfl,
        show (fun i => tailTuple u i.succ) = tailTuple t from rfl, show initTuple u 0 = u 0 from
          rfl, show (fun i => initTuple u i.succ) = initTuple t from rfl, show u (Fin.last m).succ =
          t (Fin.last m) from rfl, show ∀ a l (c : F), bI a (single l c) = single (a :: l) c from
          fun _ _ _ => mapDomain_single]; abel
  exact dR ((cu b).comp _) ((dw b).comp _) (fun u => match r, u with
    | 0, _ | 1, _ => by simp [normDiffExt, e8, dw, fF]
    | _ + 2, u => by simpa [normDiffExt, e8, dw] using hd _ u) z
private lemma lg (u v i j) {x : List ι →₀ F} (hx : d8 x = x) (y) :
  bp (bI u (bI v x)) (bI i (bI j y)) = bI u (bI v (bp x (bI i (bI j y)))) +
   (bI i (bI u (bp (bI v x) (bI j y))) - bI u (bI i (bp (bI v x) (bI j y)))) +
   bI i (bI j (bp (bI u (bI v x)) y)) := by simp [h8, h5, hx]; abel
private noncomputable def db (u v : ι) : ℕ -> List ι →₀ F
  | 0 => single [] 1 | m + 1 => bI u (bI v (db u v m))
private lemma kj (u v : ι) : ∀ m, d8 (F := F) (db u v m) = db u v m
  | 0 => by simp [db, fc] | m + 1 => by simp [db, h5, kj u v m]
/-- Shuffle symmetry. -/
theorem normShuf_comm (r s : ℕ) (x : NormChain b r) (y : NormChain b s) :
  normChainCast b (add_comm s r) (normShuf b s r y x) =
   (-1 : ℤ) ^ (r * s) • normShuf b r s x y :=
 iZ b <| by rw [fH, fG, k9, map_zsmul, fG]
/-- Shuffle associativity. -/
theorem normShuf_assoc (r s t : ℕ) (x : NormChain b r) (y : NormChain b s) (z : NormChain b t) :
  normChainCast b (add_assoc r s t) (normShuf b (r + s) t (normShuf b r s x y) z) =
   normShuf b r (s + t) x (normShuf b s t y z) := iZ b <| by simp [fH, fG, kg]
/-- Shuffle Leibniz. -/
theorem normDiff_normShuf (hb : b none = 1) (r s : ℕ) (x : NormChain b r) (y : NormChain b s)
  (hrs : 0 < r + s) :
  normDiff b (r + s - 1) (normChainCast b (Nat.sub_add_cancel hrs).symm (normShuf b r s x y)) =
   (if hr : 0 < r then normChainCast b (Nat.sub_add_comm (Nat.succ_le_of_lt hr)).symm
    (normShuf b (r - 1) s (normDiffExt b r x) y) else 0) +
   (-1 : ℤ) ^ r • (if hs : 0 < s then normChainCast b
    (Nat.add_sub_assoc (Nat.succ_le_of_lt hs) r).symm
    (normShuf b r (s - 1) x (normDiffExt b s y)) else 0) := iZ b <| by
 rw [← aL b hb, show cu b _ = _ from iF b (r + s - 1 + 1) _, fH, fG, lN, lT]
 simp only [map_add, map_zsmul, LinearMap.smul_apply]
 refine congrArg₂ _ ?_ (congrArg _ ?_) <;> (split_ifs with h <;> [simp [fH, fG, iF];
  (cases Nat.eq_zero_of_not_pos h; simp [← iF b 0, normDiffExt])])
noncomputable def singleDivPow (u v : ι) : (m : ℕ) → NormChain b (2 * m)
  | 0 => single elim0 1
  | m + 1 => normCons b (2 * m + 1) u (normCons b (2 * m) v (singleDivPow u v m))
private lemma i1 (u v) : ∀ m, cu b (singleDivPow b u v m) = db u v m
  | 0 => by simp [singleDivPow, e8, db]
  | m + 1 => by
      change cu (n := 2 * m + 1 + 1) b (normCons b _ u _) = _; simp [kF, i1 u v m, db]
private lemma lG (a c) :
  (a + 1 + (c + 1)).choose (a + 1) = (a + (c + 1)).choose a + (a + 1 + c).choose (a + 1) := by
 simpa only [Nat.add_succ, Nat.add_right_comm a 1 c] using Nat.choose_succ_succ (a + c + 1) a
private theorem bJ (u v : ι) : ∀ a c : ℕ,
    normChainCast b (Nat.mul_add 2 a c).symm
      (normShuf b (2 * a) (2 * c) (singleDivPow b u v a) (singleDivPow b u v c)) =
      ((a + c).choose a : ℕ) • singleDivPow b u v (a + c) :=
  let s := db (F := F) u v
  let rec sh : ∀ a c, bp (s a) (s c) = (a + c).choose a • s (a + c)
    | 0, _ | _ + 1, 0 => by simp [s, db, (e7 _).1, (e7 _).2]
    | a + 1, c + 1 => by
      dsimp only [s]; rw [db, db, lg _ _ _ _ (kj u v a), sub_self, add_zero, ← db, ← db,
        sh a (c + 1), sh (a + 1) c, lG, add_nsmul, Nat.add_right_comm a 1 c,
        Nat.add_right_comm a 1 (c + 1)]; simp only [s, db, map_nsmul]; rfl
  fun _ _ => iZ b <| by simp [fH, fG, i1, s, sh]
noncomputable def normDivPowList (z : NormChain b 2) :
    List (Fin 2 → ι) → ∀ m : ℕ, NormChain b (2 * m)
  | [], 0 => single elim0 1 | [], _ + 1 => 0
  | w :: L, m => ∑ a : Fin (m + 1), (z w) ^ a.1 • normChainCast b
      ((Nat.mul_add 2 a.1 (m - a.1)).symm.trans
        (congrArg (2 * ·) (Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2))))
      (normShuf b (2 * a.1) (2 * (m - a.1))
        (singleDivPow b (w 0) (w 1) a.1) (normDivPowList z L (m - a.1)))
/-- Divided power. -/
noncomputable def normDivPow (z : NormChain b 2) (m : ℕ) : NormChain b (2 * m) :=
 let _ : LinearOrder (Fin 2 → ι) :=
  @linearOrderOfSTO _ (WellOrderingRel (α := Fin 2 → ι)) _ (Classical.decRel _)
 normDivPowList b z (z.support.sort (· ≤ ·)) m
private lemma lz {P : (ℕ -> List ι →₀ F) -> NormChain b 2 -> Prop} (z : NormChain b 2)
  (h : ∀ L, P (fun n => cu b (normDivPowList b z L n)) (L.map fun w => single w (z w)).sum) :
  P (fun n => cu b (normDivPow b z n)) z := by
 let _ := @linearOrderOfSTO _ (WellOrderingRel (α := Fin 2 -> ι)) _ (Classical.decRel _)
 simpa only [normDivPow, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq,
  show (z.support.val.map fun w => single w (z w)).sum = z.sum single from rfl, z.sum_single]
  using h (z.support.sort (· ≤ ·))
/-- Boundary of `z^{[m]}`. -/
lemma normDivPow_cycle (hb : b none = 1) (z : NormChain b 2) :
    (∀ m : ℕ, normDiff b (2 * m + 1) (normDivPow b z (m + 1)) =
      normChainCast b (Nat.add_comm 1 (2 * m))
        (normShuf b 1 (2 * m) (normDiff b 1 z) (normDivPow b z m))) ∧
    (normDiff b 1 z = 0 → ∀ m : ℕ, normDivPow b z m ∈ normCycles b (2 * m)) := by
  let B u v := lB (F := F) b (b (some u)) (b (some v))
  let rec D (u v) : ∀ m, dw b (db u v (m + 1)) = bp (B u v (single [] 1)) (db u v m)
    | 0 => by simp [B, db, dw, fF, ← dX, (e7 _).2]
    | m + 1 => by rw [db, iI, ig, iI, map_sub, D u v m]; simp only [db]; simp [B, (kV ..).1,
        fc, (e7 _).1, ig, kp b (b (some v))]
  have Z L : cu b (normDivPowList b z L 0) = single [] 1 := by
    induction L <;> simp [normDivPowList, e8, fH, singleDivPow, am b 0, *]
  have E : dw (F := F) b (single [] 1) = 0 := by simp [dw, fF]
  refine (and_iff_left_of_imp fun c o m => by
    cases m <;> [trivial; exact show normDiff b _ _ = 0 by simp [c, o]]).mpr fun m => iZ b ?_
  rw [← aL b hb, ← aL b hb, fH, fG,
    show cu b _ = _ from iF b (2 * m + 2) _, iF b 2]; revert m
  refine lz b (P := fun q s => ∀ n, dw b (q (n + 1)) = bp (dw b (cu b s)) (q n)) z fun L => ?_
  induction L with
  | nil => simp [normDivPowList, dw]
  | cons w L ih =>
    intro n; have C {p q} (e : p = q) :
      cu b (normDivPowList b z L p) = cu b (normDivPowList b z L q) := e ▸ rfl
    simp only [normDivPowList, List.map_cons, List.sum_cons, map_sum, map_smul, map_add,
      LinearMap.add_apply, fH, fG, i1, lN, kj, smul_add, Finset.sum_add_distrib]
    refine congrArg₂ _ (by
      rw [Fin.sum_univ_succ]; simp [D, show db (w 0) (w 1) 0 = single [] 1 from rfl, E,
        show dw b (cu b (single w (z w))) = z w • B (w 0) (w 1) (single [] 1) by
          rw [← smul_single_one, map_smul, map_smul]; simp [B, e8, ofFn_succ, dw, fF],
        fun x : Fin (n + 1) => C (Nat.succ_sub_succ n x.1), kg, smul_smul, pow_succ',
        mul_comm (z w)]) ?_
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, Z]
    simpa [E] using Finset.sum_congr rfl fun a _ => congrArg (z w ^ a.1 • ·) <| by
      rw [C (Nat.succ_sub (by omega)), ih, ← kg, ← iF b 2, ← i1 b (w 0) (w 1), k9,
        show (2 - 1) * (2 * a.1) = 2 * a.1 from one_mul _, (even_two_mul _).neg_one_pow, one_zsmul,
        iF b 2, i1, kg]
private def gR (pr : ι -> ι -> F) : List ι -> F | i :: j :: l => pr i j * gR pr l | _ => 1
/-- Pairing formula. -/
theorem symmetric_cocycle_dividedPower_pairing {β : BarCochain k F 2}
    (hβ : IsSymmetricTwoCochain β) (z : NormChain b 2) (m : ℕ) :
    normPair b (2 * m) (barCupPow β m) (normDivPow b z m) = (normPair b 2 β z) ^ m := by
  let p i j := β ![b (some i), b (some j)]; let P := linearCombination F (gR p)
  have Q i j x : P (bI i (bI j x)) = p i j * P x :=
    dR (P.comp ((bI i).comp _)) (p i j • P) (fun _ => by simp [P, ← dX, gR]) x
  let rec S (u v) : ∀ a c (l : List ι), l.length = 2 * c →
      P (bp (db u v a) (single l 1)) = (a + c).choose a * p u v ^ a * gR p l
    | 0, _, _, _ => by simp [db, (e7 _).1, P]
    | a + 1, 0, [], _ => by
      simpa [(e7 _).2, db, Q, gR, pow_succ'] using congrArg (p u v * ·) (S u v a 0 [] rfl)
    | a + 1, c + 1, i :: j :: l, h => by
      rw [db, dX i, dX j, lg _ _ _ _ (kj u v a)]; simp only [map_add, map_sub, Q,
        show p i u = p u i from hβ .., sub_self, add_zero, ← dX, show bI u (bI v (db u v a)) =
          db u v (a + 1) from rfl, S u v a (c + 1) _ h, S u v (a + 1) c l (by simp at h; omega),
        gR, lG, Nat.cast_add, pow_succ']; ring
    | _ + 1, 0, _ :: _, h | _ + 1, _ + 1, [], h | _ + 1, _ + 1, [_], h => by
      simp only [List.length_cons, List.length_nil] at h; omega
  have T (w : Fin 2 → ι) : (fun t => b (some (w t))) = ![b (some (w 0)), b (some (w 1))] :=
    funext fun | 0 => rfl | 1 => rfl
  let rec H : ∀ n (u : Fin (2 * n) → ι), barCupPow β n (fun t => b (some (u t))) = gR p (ofFn u)
    | 0, _ => rfl
    | n + 1, u => by
      rw [ofFn_succ, ofFn_succ, gR, ← H n]
      exact congrArg₂ _ (congrArg β (T _)) (congrArg (barCupPow β n) <| funext fun i =>
        congrArg (b ∘ some ∘ u) (Fin.ext (add_comm 2 i.1)))
  rw [dR (normPair b _ _) (P.comp (cu b))
    (fun u => by simpa [ak, e8, P] using H m u) _]; revert m
  refine lz b (P := fun q s => ∀ n, P (q n) = normPair b 2 β s ^ n) z fun L => ?_
  induction L with
  | nil => rintro (_ | _) <;> simp [normDivPowList, e8, P, gR]
  | cons w L ih =>
    intro n; simp only [normDivPowList, List.map_cons, List.sum_cons, map_sum, map_add, add_pow,
      ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ => ?_
    let c := n - a.1; let r : F := (a.1 + c).choose a.1 * p (w 0) (w 1) ^ a.1
    have K (x : NormChain b (2 * c)) : P (bp (db (w 0) (w 1) a.1) (cu b x)) = r * P (cu b x) :=
      dR (P.comp ((bp _).comp (cu b))) (r • P.comp (cu b))
        (fun u => by simpa [e8, P, r] using S _ _ a.1 c (ofFn u) (by simp)) x
    simp [fH, fG, i1, K, r, c, ih, Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2), ak,
      mul_pow, p, T w]; ring
end
section
open Submodule Finsupp LinearMap DirectSum
variable {k F ι : Type u} [Field k] [Field F] [Algebra k F] (b : Basis (Option ι) k F)
lemma nBij (hb : b none = 1) (n : ℕ) : Function.Bijective (barHHToDualNormHH b hb n) := by
  have M {m} (p : Subspace F (NormChain b m)) (μ : Module.Dual F p) :
      ∃ g, IsNormCochain k F m g ∧ ∀ x (h : x ∈ p), normPair b m g x = μ ⟨x, h⟩ :=
    ⟨_, aT b hb m fun u => p.dualLift μ (single u 1), fun x h => (dR _
      (p.dualLift μ) (fun _ => by simp [ak, a5]) x).trans
      (p.dualLift_of_mem h)⟩
  have Z {m f} hf (h : ∀ u, normPair b m f (single u 1) = 0) : f = 0 :=
    kC b hb hf (fun _ _ _ => rfl) fun u => by simpa [ak] using h u
  refine ⟨(injective_iff_map_eq_zero _).mpr <| ind fun v r => ?_, fun ψ => ?_⟩
  · obtain ⟨f, c, y, o⟩ := (barHH_normalized_rep_and_exact k F).1 n v.1 v.2
    have t : barHHMk v.1 v.2 = barHHMk f c := (Submodule.Quotient.eq _).mpr o
    have K z h := (iP b hb c y ⟨z, h⟩).symm.trans <|
      (congrArg (barHHToDualNormHH b hb n · _) t.symm).trans congr($(r) _)
    refine t.trans ((Quotient.mk_eq_zero _).mpr (show f ∈ barCoboundaries .. from ?_))
    rcases n with _ | m; · exact Z y fun _ => K _ trivial
    let e := (normDiff b m).quotKerEquivRange; let q := liftQ _ (normPair b _ f) K
    obtain ⟨g, s, p⟩ := M _ (q.comp e.symm.toLinearMap)
    exact ⟨g, kC b hb (ao s) y fun u => by
      simpa [ak] using (af b hb s (single u 1)).trans <|
        (p _ ⟨_, rfl⟩).trans <| (congrArg q (e.symm_apply_apply (Submodule.Quotient.mk _))).trans
          (liftQ_apply ..)⟩
  · obtain ⟨f, y, p⟩ := M (normCycles b n) (ψ.comp (normBoundaries b n).mkQ)
    have c : f ∈ barCocycles k F n := Z (ao y) fun u =>
      have d : normDiff b n (single u 1) ∈ normCycles b n := by
        cases n <;> [trivial; exact congr($(cl b hb _) _)]
      by simpa [show (normBoundaries b n).mkQ ⟨_, d⟩ = 0 from (Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩]
           using (af b hb y (single u 1)).trans (p _ d)
    exact ⟨barHHMk f c, ext <| ind fun z => (iP b hb c y z).trans (p z.1 z.2)⟩
/-- Dual iso. -/
noncomputable def barHHEquivDualNormHH (hb : b none = 1) (n : ℕ) :
  BarHH k F n ≃ₗ[F] Module.Dual F (NormHH b n) :=
 .ofBijective (barHHToDualNormHH b hb n) (nBij b hb n)
/-- Non-nilpotence. -/
theorem symmetric_cocycle_not_isNilpotent (hb : b none = 1) {β : BarCochain k F 2}
    (hβc : β ∈ barCocycles k F 2) (hβn : IsNormCochain k F 2 β) (hβs : IsSymmetricTwoCochain β)
    {z : NormChain b 2} (hz : normDiff b 1 z = 0) (hpair : normPair b 2 β z ≠ 0) :
    ¬ IsNilpotent (of (BarHH k F) 2 (barHHMk β hβc)) ∧
    ¬ IsNilpotent ((yonedaAlgebraEquivBarCohomology k F).symm
      (of (BarHH k F) 2 (barHHMk β hβc))) :=
  let α := of (BarHH k F) 2 (barHHMk β hβc)
  let rec P : ∀ m, ∃ c, IsNormCochain k F (2 * m) (barCupPow β m) ∧
      α ^ m = of _ (2 * m) (barHHMk (barCupPow β m) c)
    | 0 => ⟨barConst_mem_cocycles 1, fun _ => finZeroElim, rfl⟩
    | m + 1 => let ⟨c, p, ih⟩ := P m; let q := barCup_cocycle hβc c
        let e := (add_comm 2 _).trans (Nat.mul_succ 2 m).symm
        ⟨k7 (P := fun n => (· ∈ barCocycles k F n)) e q, fun v i hi => by
          rw [barCupPow, MultilinearMap.domDomCongr_apply, it]
          exact if h : i.1 < 2 then mul_eq_zero_of_left (hβn _ ⟨i.1, h⟩ hi) _ else
            mul_eq_zero_of_right _ (p _ ⟨i.1 - 2, by omega⟩
              ((congrArg v (Fin.ext (by dsimp; omega))).trans hi)),
        by rw [pow_succ', ih, of_mul_of]; exact of_eq_of_gradedMonoid_eq (kk e q _ fun _ => rfl)⟩
  have N : ¬ IsNilpotent α := fun ⟨m, hm⟩ =>
    let ⟨c, p, hp⟩ := P m
    pow_ne_zero m hpair <| by simpa [show barHHMk (barCupPow β m) c = 0 by classical
        simpa using congr($(hp.symm.trans hm) (2 * m)),
      symmetric_cocycle_dividedPower_pairing b hβs] using
      (iP b hb c p ⟨_, (normDivPow_cycle b hb z).2 hz m⟩).symm
  ⟨N, fun ⟨m, h⟩ => N ⟨m, by simpa using congrArg (yonedaAlgebraEquivBarCohomology k F) h⟩⟩
end
end
section
open Finset Equiv Equiv.Perm Function DirectSum GradedMonoid Algebra Submodule
open Subsingleton (elim)
open Module (Basis Dual)
open Finsupp (support_mono single_apply)
open Fintype (piFinset mem_piFinset card_coe card_prod)
private abbrev vA := @DirectSum.smul_apply
private abbrev vR := @Fintype.card_fin
private abbrev vL {a b} := @sum_eq_single a b
private abbrev vN {a b} := @sum_congr a b
private abbrev vH {g} := @mul_assoc g
private abbrev vP := LinearOrder
private abbrev vB := DecidableEq
private abbrev vK {s r} := @MvPolynomial.coeff_mul s r
private abbrev vU {a} := @subset_union_left a
private abbrev vW {a b} := @sum_eq_zero a b
private abbrev qO {a} := @subset_union_right a
private abbrev qG {a} := @Finset.sdiff_sdiff_eq_self a
private abbrev vQ {a} := @disjoint_left a
private abbrev qD {a b} := @StrictMono a b
private abbrev qU {a} := @of_eq_of_gradedMonoid_eq ℕ a
private abbrev qR {X Y : Sort*} {a b} := @congrArg X Y a b
private abbrev qB {X a b} := @mem_powerset X a b
private abbrev qK {X a b k} := @mem_powersetCard X a b k
private abbrev qZ {X p} [DecidablePred p] {s a} := @mem_filter X p _ s a
private abbrev qJ {X Y s} [vB Y] := @card_image_of_injective X Y s _
private abbrev qF := @DFinsupp.finsetSum_apply
private abbrev qH := @algebraMap_eq_smul_one
private abbrev qN := ULift.{u} ℕ
private abbrev vM := MvPolynomial
private abbrev vO := @of_mul_of
private abbrev vS := @of_eq_same
private abbrev vD := @sum_add_distrib
private abbrev vC := @MvPolynomial.coeff_sum
private abbrev vF {X : Sort*} {Y : X -> Sort*} {a b} := @congrFun X Y a b
open scoped symmDiff
/-- Sh. -/
def IsShuffle (r s : ℕ) (σ : Perm (Fin (r + s))) : Prop :=
 StrictMono (fun i : Fin r => σ (.castAdd s i)) ∧ StrictMono (fun j : Fin s => σ (.natAdd r j))
instance instDecidableIsShuffle (r s : ℕ) (σ : Perm (Fin (r + s))) : Decidable (IsShuffle r s σ) :=
 inferInstanceAs (Decidable ((∀ a b, a < b → σ _ < σ _) ∧ ∀ a b, a < b → σ _ < σ _))
/-- Sh. -/
def shuffleFinset (r s : ℕ) : Finset (Perm (Fin (r + s))) := univ.filter (IsShuffle r s)
section
variable {r s : ℕ}
private lemma qL (i : Fin r) (j : Fin s) : Fin.castAdd s i < .natAdd r j := by
 simp [Fin.lt_def]; omega
private def bh (τ₁ : Perm (Fin r)) (τ₂ : Perm (Fin s)) : Perm (Fin (r + s)) :=
 finSumFinEquiv.permCongr (τ₁.sumCongr τ₂)
private lemma bb (τ₁ : Perm (Fin r)) (τ₂ : Perm (Fin s)) (i : Fin r) :
 bh τ₁ τ₂ (.castAdd s i) = .castAdd s (τ₁ i) := by
 simp [bh, ← finSumFinEquiv_apply_left]
private lemma bC (τ₁ : Perm (Fin r)) (τ₂ : Perm (Fin s)) (j : Fin s) :
 bh τ₁ τ₂ (.natAdd r j) = .natAdd r (τ₂ j) := by
 simp [bh, ← finSumFinEquiv_apply_right]
private lemma c3 (τ₁ : Perm (Fin r)) (τ₂ : Perm (Fin s)) :
 sign (bh τ₁ τ₂) = sign τ₁ * sign τ₂ := by rw [bh, sign_permCongr, sign_sumCongr]
private abbrev jN (w : Perm (Fin (r + s))) := univ.image fun i => w (.castAdd s i)
private lemma zC (w : Perm (Fin (r + s))) : #(jN w) = r :=
 (qJ _ (w.injective.comp (Fin.castAdd_injective r s))).trans (vR r)
private lemma jW (w : Perm (Fin (r + s))) : (univ.image fun j => w (.natAdd r j)) = (jN w)ᶜ :=
 ext fun x => by obtain ⟨_ | _, e⟩ := finSumFinEquiv.surjective (w.symm x) <;>
  simp [← w.eq_symm_apply, ← e, (qL ..).ne, (qL ..).ne']
private lemma io {I} [vP I] (S : Finset I) {n} (h : #S = n) :
 univ.image (S.orderEmbOfFin h) = S := coe_inj.mp (by simp)
private lemma sm {A : Finset (Fin (r + s))} (h : #A = r) : ∃ w ∈ shuffleFinset r s, jN w = A :=
 let q := ((A.orderIsoOfFin h).toEquiv.sumCongr ((Aᶜ.orderIsoOfFin (by simp [card_compl, h])
  ).toEquiv.trans (.subtypeEquivRight fun _ => mem_compl))).trans (.sumCompl _)
 ⟨finSumFinEquiv.symm.trans q, by simp [shuffleFinset, IsShuffle, StrictMono, q,
  ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right], by
  simp only [jN, trans_apply, ← finSumFinEquiv_apply_left, symm_apply_apply]; exact io A h⟩
private lemma jZ {u w : Perm (Fin (r + s))} (a : u ∈ shuffleFinset r s) (b : w ∈ shuffleFinset r s)
 (e : jN u = jN w) : u = w :=
 have f {n} {p q : Fin n -> _} (x : qD p) (y : qD q) (h : univ.image p =
  univ.image q) := vF <| (x.range_inj y).mp (by simpa using coe_inj.mpr h)
 let p := (qZ.mp a).2; let q := (qZ.mp b).2
 Perm.ext fun x => x.addCases (f p.1 q.1 e) (f p.2 q.2 (by rw [jW, jW, e]))
variable (r s) in
private lemma bG : ∃ e : {σ // σ ∈ shuffleFinset r s} × Perm (Fin r) × Perm
 (Fin s) ≃ Perm (Fin (r + s)), ∀ x, e x = x.1.1 * bh x.2.1 x.2.2 :=
 ⟨ofBijective _ <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨⟨_, p⟩, _, _⟩
  ⟨⟨_, q⟩, _, _⟩ (h : _ * _ = _ * _) => by
  have L (z : Perm _) (a : Perm (Fin r)) (b : Perm (Fin s)) : jN (z * bh a b) = jN z :=
   ext fun _ => by simp only [jN, mem_image, mem_univ, true_and, mul_apply, bb]
                   exact ⟨fun ⟨i, e⟩ => ⟨a i, e⟩, fun ⟨i, e⟩ => ⟨a.symm i, by simp [e]⟩⟩
  cases jZ p q (by simpa [L] using qR jN h); have b := Perm.ext_iff.mp (mul_left_cancel h)
  exact Prod.ext rfl (Prod.ext (Perm.ext fun i => by
   simpa [bb] using b (.castAdd s i)) (Perm.ext fun j => by
   simpa [bC] using b (.natAdd r j))), by
  rw [card_prod, card_prod, card_coe, card_bij (fun w _ => jN w) (fun w _ => qK.mpr
   ⟨subset_univ _, zC w⟩) (fun _ a _ => jZ a) fun _ m => let ⟨w, p, q⟩ := sm (qK.mp m).2; ⟨w, p, q⟩]
  simp only [card_powersetCard, card_univ, Fintype.card_perm, vR, ← vH]
  exact Nat.choose_symm_add .. ▸ Nat.add_choose_mul_factorial_mul_factorial r s⟩,
  fun _ => rfl⟩
end
/-- Fm. -/
abbrev AltForm (F V : Type u) [CommRing F] [AddCommGroup V] [Module F V] (n : ℕ) : Type u :=
 AlternatingMap F V F (Fin n)
section
variable {F V : Type u} [CommRing F] [AddCommGroup V] [Module F V] {r s : ℕ}
def wA (p : AltForm F V r) (q : AltForm F V s) (v : Fin (r + s) → V) : F :=
 ∑ w ∈ shuffleFinset r s, (sign w : ℤ) • (p (v ∘ w ∘ .castAdd s) * q (v ∘ w ∘ .natAdd r))
lemma wx (p : AltForm F V r) (q : AltForm F V s) : (∃ M : MultilinearMap F (fun _ : Fin (r + s) =>
 V) F, wA p q = M) ∧ ∀ v a b, v a = v b → a ≠ b → wA p q v = 0 := by
 refine ⟨⟨∑ w ∈ shuffleFinset r s, (sign w : ℤ) • (p.1.smulRight q.1).uncurrySum.domDomCongr
  (finSumFinEquiv.trans w), by ext; simp [wA, _root_.sum_apply]; rfl⟩, fun v a b _ N => ?_⟩
 obtain ⟨e, E⟩ := bG r s; let g w := e.symm (.swap a b * w)
 let B w := bh (g w).2.1 (g w).2.2
 have d w : .swap a b * w = (g w).1.1 * B w := (e.apply_symm_apply _).symm.trans (E _)
 refine sum_involution (fun w _ => (g w).1.1) (fun w _ => ?_) (fun w _ Z U => Z ?_)
  (fun w _ => (g w).1.2) fun w m => qR (·.1.1) <| e.symm_apply_eq.mpr <| (?_ : _ = _).trans
  (E ⟨⟨w, m⟩, (g w).2.1⁻¹, (g w).2.2⁻¹⟩).symm
 · have M {n} (o : AltForm F V n) (f : Fin n → _) t (_ : ∀ i, B w (f i) = f (t i)) :
     o (v ∘ w ∘ f) = sign t • o (v ∘ (g w).1.1 ∘ f) := (qR ⇑o <| funext fun i => by
      have := qR v (Perm.ext_iff.mp (d w) (f i)); dsimp at this ⊢; grind).trans (o.map_perm _ t)
   have h := qR (sign · * sign (B w)) (d w)
   rw [map_mul, map_mul, sign_swap N, neg_one_mul, neg_mul, vH, Int.units_mul_self, mul_one,
    neg_eq_iff_eq_neg] at h
   rw [M p _ _ (bb _ _), M q _ _ (bC _ _), smul_mul_smul_comm,
    ← c3, Units.smul_def, smul_smul,
    ← Units.val_mul, qR (·.1) h, Units.val_neg, neg_smul, neg_add_cancel]
 · have z {n} (o : AltForm F V n) (f : Fin n → _) i (t : Perm _) (u : f i = w.symm a)
    (k : B w (f i) = f (t i)) : o (v ∘ w ∘ f) = 0 := by
    have := (Perm.ext_iff.mp (d w) (f i)).symm
    rw [mul_apply, mul_apply, U, k, u, apply_symm_apply, swap_apply_left] at this
    exact o.map_eq_zero_of_eq _ (i := i) (j := t i) (by dsimp; grind) (by grind)
   obtain ⟨i | i, h⟩ := finSumFinEquiv.surjective (w.symm a) <;>
    [simp [z p _ i _ h (bb ..)]; simp [z q _ i _ h (bC ..)]]
 · rw [show bh (g w).2.1⁻¹ (g w).2.2⁻¹ = (B w)⁻¹ by simp [B, bh, Perm.inv_def]; rfl,
    eq_mul_inv_iff_mul_eq, vH, ← d, swap_mul_self_mul]
/-- Wg. -/
def shuffleWedge (α : AltForm F V r) (β : AltForm F V s) : AltForm F V (r + s) := ⟨⟨wA α β, fun {_}
 => (wx α β).1.elim fun M e => e ▸ M.map_update_add, fun {_} => (wx α β).1.elim fun M e => e ▸
 M.map_update_smul⟩, (wx α β).2⟩
end
/-- Cs. -/
def altConst (F V : Type u) [CommRing F] [AddCommGroup V] [Module F V] (c : F) : AltForm F V 0 :=
 .constOfIsEmpty F V (Fin 0) c
/-- Iv. -/
def finsetInvCount {I : Type u} [LinearOrder I] (A B : Finset I) : ℕ :=
 ((A ×ˢ B).filter fun q => q.2 < q.1).card
private abbrev wI {a} := @finsetInvCount a
private lemma ii {J} {K : Type u} [vP J] [vP K] {d : vB K} {f : J -> K} (h : qD f) (A B : Finset J)
 : finsetInvCount (@image _ _ d f A) (@image _ _ d f B) = wI A B := by
 cases elim d LinearOrder.toDecidableEq; have i := h.injective
 simp [finsetInvCount, ← prodMap_image_product, filter_image, h.lt_iff_lt, qJ _ (i.prodMap i)]
private def eM {R J : Type u} [CommRing R] [vP J] (X Y : Finset J -> R) (S : Finset J) :=
 ∑ A ∈ S.powerset, (-1 : ℤ) ^ wI A (S \ A) • (X A * Y (S \ A))
abbrev wB {A : ℕ → Type u} := @GradedMonoid.mk ℕ A
def GAl {F : Type u} (A : ℕ → Type u) [∀ n, Add (A n)] [∀ n, SMul F (A n)] (u : F → A 0) (m : ∀ {i
 j}, A i → A j → A (i + j)) := (∀ {i j} a (b c : A j), m (i := i) a (b + c) = m a b + m a c) ∧ (∀ {i
 j} (a b : A i) c, m (j := j) (a + b) c = m a c + m b c) ∧ (∀ r (x : GradedMonoid A), wB _ (m (u r)
 x.2) = wB x.1 (r • x.2)) ∧ (∀ r (x : GradedMonoid A), wB _ (m x.2 (u r)) = wB x.1 (r • x.2)) ∧ ∀ a
 b c : GradedMonoid A, wB _ (m (m a.2 b.2) c.2) = wB _ (m a.2 (m b.2 c.2))
lemma z0 {G H : Type u} [AddGroup G] [AddGroup H] (f : G → H) (h : ∀ x y, f (x + y) = f x + f y) :
 f 0 = 0 := by simpa using (h 0 0).symm
private lemma gE {A : ℕ -> Type u} {X} (E : ∀ {n}, A n -> X) (i : ∀ {n} {x y : A n}, E x = E y → x =
 y) {a b} (h : a = b) {x : A a} {y : A b} (e : E x = E y) : wB a x = wB b y := by
 cases h; exact qR _ (i e)
section
variable {F : Type u} [CommRing F] {A B : ℕ → Type u} [∀ n, AddCommGroup (A n)]
 [∀ n, Module F (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module F (B n)]
lemma lo (f : ∀ n, A n →ₗ[F] B n) {n} (a : A n) : lmap f (of A n a) = of B n (f n a) := by
 rw [← lof_eq_of F, lmap_lof, lof_eq_of]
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
 (c • x) * y = c • (x * y) ∧ x * (c • y) = c • (x * y) :=
 have e z : of A 0 (u c) * z = c • z ∧ z * of A 0 (u c) = c • z := DirectSum.induction_on z
  (by simp) (fun n a => by
   rw [vO, vO, show c • of A n a = of A n (c • a) by
    rw [← lof_eq_of F, ← lof_eq_of F, map_smul]]
   exact ⟨qU (h.2.2.1 c ⟨n, a⟩), qU (h.2.2.2.1 c ⟨n, a⟩)⟩)
  fun _ _ p q => by simp [smul_add, mul_add, add_mul, p, q]
 ⟨by rw [← (e x).1, vH, (e _).1], by rw [← (e y).2, ← vH, (e _).2]⟩
lemma dl (f : ∀ n, A n →ₗ[F] B n) (m : ∀ {r s} a b, f (r + s) (GMul.mul a b) =
 GMul.mul (f r a) (f s b)) (x y) : lmap f (x * y) = lmap f x * lmap f y := by
 induction x using DirectSum.induction_on <;> [simp; (induction y using DirectSum.induction_on <;>
  [simp; simp [vO, m]; simp_all [mul_add]]); simp_all [add_mul]]
noncomputable def dE [Algebra F (⨁ n, A n)] [Algebra F (⨁ n, B n)] (e : ∀ n, A n ≃ₗ[F] B n) (m : ∀
 {r s} a b, e (r + s) (GMul.mul a b) = GMul.mul (e r a) (e s b)) (c : ∀ r, lmap (fun n =>
 (e n).1) (algebraMap F _ r) = algebraMap F _ r) : (⨁ n, A n) ≃ₐ[F] (⨁ n, B n) := ⟨⟨lmap fun n =>
 (e n).1, lmap fun n => (e n).symm.1, fun x => DFinsupp.ext fun n => (e n).symm_apply_apply (x n),
 fun x => DFinsupp.ext fun n => (e n).apply_symm_apply (x n)⟩, dl _ m, map_add _, c⟩
end
/-- Ix. -/
abbrev ExtPolyIdx (J I₁ : Type u) (n : ℕ) : Type u :=
 {p : Finset J × (I₁ →₀ ℕ) // #p.1 + 2 * (p.2.sum fun _ m => m) = n}
section
variable {I₁ : Type u}
noncomputable def finsuppSubFinset (μ : I₁ →₀ ℕ) : Finset (I₁ →₀ ℕ) :=
 let d := Classical.decEq I₁; @image _ _ (Classical.decEq _) (fun f : μ.support → ℕ => μ.support.sum
  fun r => @dite _ (r ∈ μ.support) (@decidableMem _ d _ _) (fun h => .single r (f ⟨r, h⟩)) fun _ =>
  0) (@piFinset _ (Classical.decEq _) _ _ fun r => range (μ r.1 + 1))
private lemma b8 (μ ν : I₁ →₀ ℕ) : ν ∈ finsuppSubFinset μ ↔ ν ≤ μ := by
 classical
 rw [show finsuppSubFinset μ = (piFinset fun r : μ.support => range (μ r.1 + 1)).image _ by
  unfold finsuppSubFinset; convert rfl]
 have s (f : μ.support -> ℕ) x : (∑ r ∈ μ.support, (if h : r ∈ μ.support then .single r (f ⟨r, h⟩)
  else (0 : I₁ →₀ ℕ)) x) = if h : x ∈ μ.support then f ⟨x, h⟩ else 0 := by
  rw [vL x (by grind) (by simp +contextual)]; split_ifs <;> simp
 simp only [mem_image, mem_piFinset, mem_range, Nat.lt_succ_iff, Finsupp.ext_iff,
  Finsupp.finsetSum_apply, s]
 exact ⟨fun ⟨_, h, e⟩ x => by rw [← e x]; split_ifs with m <;> [exact h ⟨x, m⟩; simp],
  fun h => ⟨(ν ·.1), (h ·.1), fun x => by split_ifs <;> [rfl; (have := h x; simp_all)]⟩⟩
private lemma ms {u v : I₁ →₀ ℕ} : v ∈ finsuppSubFinset u ↔ v ≤ u := b8 u v
private abbrev dg (u : I₁ →₀ ℕ) := u.sum fun _ m => m
private lemma fd {u v : I₁ →₀ ℕ} (h : u ≤ v) : dg (v - u) + dg u = dg v := (Finsupp.sum_add_index'
 (fun _ => rfl) fun _ _ _ => rfl).symm.trans (by rw [tsub_add_cancel_of_le h])
end
/-- Cc. -/
abbrev ExtPolyTerm (F J I₁ : Type u) (n : ℕ) : Type u := ExtPolyIdx J I₁ n → F
private abbrev qP := ExtPolyTerm
lemma extPolyMul_snd_deg {J I₁ : Type u} [DecidableEq J] {n₁ n₂ : ℕ} (q : ExtPolyIdx J I₁ (n₁ + n₂))
 (A : q.1.1.powerset) (ν : finsuppSubFinset q.1.2) (h : #A.1 + 2 * (ν.1.sum fun _ m => m) = n₁) :
 (q.1.1 \ A.1).card + 2 * ((q.1.2 - ν.1).sum fun _ m => m) = n₂ := by
 have := card_sdiff_add_card_eq_card (qB.mp A.2); have := q.2; have := fd (ms.mp ν.2)
 dsimp [dg] at *; omega
/-- Ml. -/
noncomputable def extPolyMul {F J I₁ : Type u} [CommRing F] [LinearOrder J] {n₁ n₂ : ℕ} (f :
 ExtPolyTerm F J I₁ n₁) (g : ExtPolyTerm F J I₁ n₂) : ExtPolyTerm F J I₁ (n₁ + n₂) := fun q => ∑ A :
 q.1.1.powerset, ∑ ν : finsuppSubFinset q.1.2, if h : #A.1 + 2 * (ν.1.sum fun _ m => m) = n₁ then
 (-1 : ℤ) ^ finsetInvCount A.1 (q.1.1 \ A.1) • (f ⟨(A.1, ν.1), h⟩ * g ⟨(q.1.1 \ A.1, q.1.2 - ν.1),
 extPolyMul_snd_deg q A ν h⟩) else 0
section
open MvPolynomial
variable {F J K : Type u} [CommRing F]
private def pE {n} (f : qP F J K n) (A : Finset J) (v : K →₀ ℕ) : F :=
 if h : #A + 2 * dg v = n then f ⟨(A, v), h⟩ else 0
private lemma pI {n} {f g : qP F J K n} (e : pE f = pE g) : f = g :=
 funext fun q => by simpa [pE, q.2] using vF (vF e q.1.1) q.1.2
private noncomputable def eU {n} (u : K →₀ ℕ) (f : qP F J K n) (A : Finset J) :
 vM K F := ∑ v ∈ finsuppSubFinset u, monomial v (pE f A v)
private lemma sb [vB K] {u : K →₀ ℕ} (f : (K →₀ ℕ) × (K →₀ ℕ) -> F) :
 (∑ x ∈ antidiagonal u, f x) = ∑ v ∈ finsuppSubFinset u, f (v, u - v) :=
 have e {x} (m : x ∈ antidiagonal u) : (x.1, u - x.1) = x := by simp [← mem_antidiagonal.mp m]
 sum_bij' (fun x _ => x.1) (fun v _ => (v, u - v)) (fun _ m => ms.mpr (mem_antidiagonal.mp m ▸
  le_self_add)) (fun _ m => by simp [add_tsub_cancel_of_le (ms.mp m)]) (fun _ => e) (by simp)
  fun _ m => by rw [e m]
private lemma eC {n} {u v : K →₀ ℕ} (h : v ≤ u) (f : qP F J K n) (A) :
 (eU u f A).coeff v = pE f A v := by classical simp [eU, vC, coeff_monomial, ms, h]
private lemma eK {u : K →₀ ℕ} {a b c d : vM K F} (p : ∀ v ≤ u, a.coeff v = c.coeff v)
 (q : ∀ v ≤ u, b.coeff v = d.coeff v) : (a * b).coeff u = (c * d).coeff u := by
 classical simp only [vK, sb]; exact vN rfl fun _ m => by rw [p _ (ms.mp m), q _ tsub_le_self]
private lemma e0 [vB J] (u : K →₀ ℕ) (c : F) (A : Finset J) :
 eU u (n := 0) (fun _ => c) A = if A = ∅ then C c else 0 := by
 rw [eU, vL 0 (fun w _ n => ?_) (by simp [ms])]; · by_cases h : A = ∅ <;> simp [pE, h]
 rw [pE, dif_neg fun h => n <| Finsupp.ext fun x => by_contra fun z => z <| sum_eq_zero_iff.mp
  (by omega : dg w = 0) x (Finsupp.mem_support_iff.mpr z), map_zero]
private lemma cr {n} (r : F) (f : qP F J K n) (S u) :
 r * (eU u f S).coeff u = pE (r • f) S u := by rw [eC le_rfl]; dsimp [pE]; split_ifs <;> simp
private lemma pe [vP J] {a b} {u v : K →₀ ℕ} (h : v ≤ u) (f : qP F J K a)
 (g : qP F J K b) (S) : pE (extPolyMul f g) S v = (eM (eU u f) (eU u g) S).coeff v := by
 classical simp only [eM, pE, extPolyMul, vC, coeff_smul, vK, sb]; split_ifs with g
 · simp_rw [sum_coe_sort_eq_attach, smul_sum]; rw [← sum_attach S.powerset]
   refine vN rfl fun A _ => (vN rfl fun w _ => ?_).trans (sum_attach ..)
   rw [eC ((ms.mp w.2).trans h), eC (tsub_le_self.trans h)]; dsimp [pE]; split_ifs with p q
   exacts [rfl, (q (extPolyMul_snd_deg ⟨(S, v), g⟩ A w p)).elim, by simp, by simp]
 · refine (vW fun _ m => smul_eq_zero_of_right _ <| vW fun _ n => ?_).symm
   rw [eC ((ms.mp n).trans h), eC (tsub_le_self.trans h)]; dsimp [pE]; have := fd (ms.mp n)
   have := card_sdiff_add_card_eq_card (qB.mp m); split_ifs <;> [omega; simp; simp; simp]
lemma epx [LinearOrder J] : GAl (ExtPolyTerm F J K) (fun c _ => c) extPolyMul := by
 have k {a b x y} h e := gE (A := qP F J K) pE pI (a := a) (b := b) h (x := x) (y := y) (funext₂ e)
 refine ⟨fun _ _ _ => by
   ext; simp only [extPolyMul, Pi.add_apply, ← vD]; congr! 2; split_ifs <;> simp [mul_add],
  fun _ _ _ => by
   ext; simp only [extPolyMul, Pi.add_apply, ← vD]; congr! 2; split_ifs <;> simp [add_mul],
  fun r x => k (zero_add _) fun S u => by
   rw [pe (u := u) le_rfl, eM, vL ∅ (by simp +contextual [e0]) (by simp)]
   simpa [e0, finsetInvCount] using cr r x.2 S u, fun r x => k (add_zero _) fun S u => by
   rw [pe (u := u) le_rfl, eM, vL S (by simp [e0, sdiff_eq_empty_iff_subset]; grind)
    (by simp)]; simpa [e0, finsetInvCount, mul_comm _ (C r)] using cr r x.2 S u,
  fun _ _ _ => k (add_assoc ..) fun S u => ?_⟩
 have c {P Q R T : _ → vM K F} (p : ∀ A, ∀ v ≤ u, (P A).coeff v = (Q A).coeff v)
  (q : ∀ A, ∀ v ≤ u, (R A).coeff v = (T A).coeff v) : (eM P R S).coeff u = (eM Q T S).coeff u :=
  by simp only [eM, vC, coeff_smul]; congr! 2; exact eK (p _) (q _)
 rw [pe (u := u) le_rfl, pe (u := u) le_rfl, c (fun _ _ l => (eC l ..).trans (pe l ..))
  fun _ _ _ => rfl, c (fun _ _ _ => rfl) fun _ _ l => (eC l ..).trans (pe l ..)]
 refine congrArg (fun p : vM K F => p.coeff u) ?_
 simp only [eM, zsmul_eq_mul, sum_mul, mul_sum, sum_sigma']; push_cast
 refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun q _ => ⟨q.1 ∪ q.2, q.1⟩) (by grind) (by grind)
  (by simp [Sigma.ext_iff]) (by simp [Sigma.ext_iff]; grind) fun ⟨C, A⟩ h => ?_
 simp only [mem_sigma, qB] at h; simp only [show (S \ A) \ (C \ A) = S \ C by grind, ← vH,
  mul_right_comm _ _ ((-1 : vM K F) ^ _), ← pow_add, finsetInvCount]
 rw [← card_union_of_disjoint (vQ.mpr (by grind)), ← card_union_of_disjoint
  (vQ.mpr (by grind)), ← filter_union, ← filter_union]; congr 5; grind
end
section
variable (F J I₁ : Type u) [CommRing F]
/-- Sr. -/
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
/-- Cc. -/
abbrev ExteriorSeriesTerm (F I : Type u) [CommRing F] [LinearOrder I] (n : ℕ) : Type u :=
 {S : Finset I // #S = n} → F
private abbrev qE := ExteriorSeriesTerm
lemma jS {I : Type u} [DecidableEq I] {r s} (S : {S : Finset I // #S = r + s})
 (A : S.1.powersetCard r) : #(S.1 \ A.1) = s := by
 rcases qK.mp A.2 with ⟨u, c⟩; simp [card_sdiff_of_subset u, S.2, c]
lemma i2 {I K : Type u} [IsEmpty K] {n} (q : ExtPolyIdx I K n) : #q.1.1 = n := by
 simpa [elim q.1.2 0] using q.2
section
variable {F I : Type u} [CommRing F] [LinearOrder I]
/-- Pd. -/
def extSeriesMul {r s : ℕ} (f : ExteriorSeriesTerm F I r) (g : ExteriorSeriesTerm F I s) :
 ExteriorSeriesTerm F I (r + s) := fun S => ∑ A : S.1.powersetCard r, (-1 : ℤ) ^ finsetInvCount A.1
 (S.1 \ A.1) • (f ⟨A.1, (mem_powersetCard.mp A.2).2⟩ * g ⟨S.1 \ A.1, jS S A⟩)
private def xE {n} (f : qE F I n) (S : Finset I) : F := if h : #S = n then f ⟨S, h⟩ else 0
private lemma jI {n} {f g : qE F I n} (e : xE f = xE g) : f = g :=
 funext fun S => by simpa [xE, S.2] using vF e S.1
private abbrev vJ {a b} := @extSeriesMul a b
private lemma xM {r s} (f : qE F I r) (g : qE F I s) {S}
 (h : #S = r + s) : vJ f g ⟨S, h⟩ = eM (xE f) (xE g) S := by
 simp only [xE, eM, extSeriesMul, sum_coe_sort_eq_attach]; rw [← sum_subset (fun _ m =>
  qB.mpr (qK.mp m).1) fun A m n => if c : #A = r then
  (n (qK.mpr ⟨qB.mp m, c⟩)).elim else by simp [c],
  ← sum_attach (S.powersetCard r)]
 exact vN rfl fun A _ => by rw [dif_pos (qK.mp A.2).2, dif_pos (jS ⟨S, h⟩ A)]
lemma im {K : Type u} {r s} (f : ExtPolyTerm F I K r) (g : ExtPolyTerm F I K s) :
 (fun S : {S : Finset I // #S = r + s} => extPolyMul f g ⟨(S.1, 0), S.2⟩) =
  extSeriesMul (fun S => f ⟨(S.1, 0), S.2⟩) fun S => g ⟨(S.1, 0), S.2⟩ := funext fun S => by
 open MvPolynomial in classical
 refine (dif_pos (S.2 : #S.1 + 2 * dg (0 : K →₀ ℕ) = _)).symm.trans ((pe (u := 0) le_rfl f g
  S.1).trans ?_); simp only [xM _ _ S.2, eM, vC, coeff_smul, vK,
  Finsupp.antidiagonal_zero, sum_singleton, eC le_rfl, pE, xE]; rfl
lemma esx : GAl (ExteriorSeriesTerm F I) (fun r _ => r) extSeriesMul :=
 let u (x : GradedMonoid (qE F I)) : GradedMonoid (qP F I PEmpty) :=
  ⟨x.1, fun q => x.2 ⟨q.1.1, i2 q⟩⟩
 let p {n} (f : qP F I PEmpty n) : qE F I n := fun S => f ⟨(S.1, 0), S.2⟩
 have t {a b x y} (e : wB (A := qP F I PEmpty) a x = wB b y) : wB a (p x) = wB b (p y) := by
  cases e; rfl
 ⟨fun _ _ _ => by ext; simp [extSeriesMul, mul_add, vD],
  fun _ _ _ => by ext; simp [extSeriesMul, add_mul, vD],
  fun r x => (qR (wB _) (im _ (u x).2).symm).trans (t (epx.2.2.1 r (u x))),
  fun r x => (qR (wB _) (im (u x).2 _).symm).trans (t (epx.2.2.2.1 r (u x))),
  fun a b c => by simpa only [p, u, im] using t (epx.2.2.2.2 (u a) (u b) (u c))⟩
variable (F I)
instance instGOneExtSeries : GOne (ExteriorSeriesTerm F I) := ⟨fun _ => 1⟩
instance instGMulExtSeries : GMul (ExteriorSeriesTerm F I) := ⟨extSeriesMul⟩
instance instGRingExtSeries : GRing (ExteriorSeriesTerm F I) := mR esx rfl
/-- Ex. -/
abbrev CompletedExteriorSeries : Type u := ⨁ n : ℕ, ExteriorSeriesTerm F I n
instance instAlgebraExtSeries : Algebra F (CompletedExteriorSeries F I) :=
 .ofModule (fun c x y => (dm esx c x y).1) fun c x y => (dm esx c x y).2
private lemma xP [vB I] : ∀ L : List I, L.Pairwise (· < ·) →
 (L.map fun a => of (qE F I) 1 fun S => if S.1 = {a} then 1 else 0).prod =
  of _ L.length fun S => if S.1 = L.toFinset then 1 else 0
 | [], _ => qR (of _ 0) (funext fun S => (if_pos (card_eq_zero.mp S.2)).symm)
 | a :: L, h => by
  cases elim ‹vB I› LinearOrder.toDecidableEq; rcases List.pairwise_cons.mp h with ⟨_, h⟩
  rw [List.map_cons, List.prod_cons, xP L h, vO, List.length_cons, add_comm _ 1]; congr 1
  ext S; change extSeriesMul _ _ S = _; rw [extSeriesMul, List.toFinset_cons]; split_ifs with e
  · rw [vL ⟨{a}, by simp [e]⟩ (by simp; grind) (by simp)]; simp [e,
     show a ∉ L by grind, sdiff_singleton_eq_erase, show wI {a} L.toFinset = 0 by
     simp [finsetInvCount, filter_eq_empty_iff]; grind]
  · exact vW fun A => by have := (qK.mp A.2).1; split_ifs <;> grind
end
private abbrev qC := CompletedExteriorSeries
/-- Eq. -/
noncomputable def extPolyEquivExtSeriesOfIsEmpty (F J I₁ : Type u) [CommRing F] [LinearOrder J] [hI
 : IsEmpty I₁] : CompletedExtPolySeries F J I₁ ≃ₐ[F] CompletedExteriorSeries F J := dE (fun _ =>
 ⟨⟨⟨fun f S => f ⟨(S.1, 0), S.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun g q => g ⟨q.1.1, i2 q⟩, fun
 f => funext fun _ => congrArg f (Subtype.ext (Prod.ext rfl (Finsupp.ext hI.elim))), fun _ =>
 rfl⟩) im fun r => (congrArg _ (algebraMap_eq_smul_one r)).trans ((map_smul _ r 1).trans
 (congrArg _ (lo _ _)))
section
variable {F V I : Type u} [CommRing F] [AddCommGroup V] [Module F V] [LinearOrder I]
 (b : Basis I F V)
/-- Ev. -/
noncomputable def altFormToSeries (n : ℕ) : AltForm F V n →ₗ[F] ExteriorSeriesTerm F I n :=
 ⟨⟨fun f S => f (b ∘ S.1.orderEmbOfFin S.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
/-- Bj. -/
theorem altFormToSeries_bijective (n : ℕ) : Bijective (altFormToSeries b n) := by
 refine ⟨fun x y h => b.ext_alternating fun p i => ?_, fun f => ?_⟩
 · have c := (qJ _ i).trans (vR n); let o := orderIsoOfFin _ c
   let w := ofBijective (fun k => o.symm ⟨p k, by simp⟩) (Finite.injective_iff_bijective.mp
    fun _ _ e => i (by simpa using o.symm.injective e))
   rw [show p = orderEmbOfFin _ c ∘ w from funext fun k => qR (·.1)
    (o.apply_symm_apply ⟨p k, by simp⟩).symm]
   exact (x.map_perm (b ∘ _) w).trans ((qR _ (vF h ⟨_, c⟩)).trans (y.map_perm ..).symm)
 · classical
   let M := (MultilinearMap.fromDFinsuppEquiv _ F fun p : Fin n → I => .mkPiRing F _ (if h :
    qD p then f ⟨_, (qJ _ h.injective).trans (vR n)⟩ else 0)
    ).compLinearMap fun _ => (finsuppLequivDFinsupp F).1 ∘ₗ b.repr.1
   refine ⟨M.alternatization, funext fun ⟨S, c⟩ => ?_⟩; let e := S.orderEmbOfFin c
   refine (M.alternatization_apply (b ∘ e)).trans <| (vL 1 (fun w _ m => by simp [M,
    show ¬qD (e <| w ·) from fun s => m <| Perm.ext <| vF <|
    ((show qD w from fun _ _ l => e.lt_iff_lt.mp (s l)).range_inj strictMono_id).mp
    (by simp)]) (by simp)).trans
    (by simpa [M, comp_def, e.strictMono] using qR f (Subtype.ext (io S c)))
lemma aW {r s} (x : AltForm F V r) (y : AltForm F V s) :
 altFormToSeries b (r + s) (shuffleWedge x y) =
  extSeriesMul (altFormToSeries b r x) (altFormToSeries b s y) := funext fun ⟨S, c⟩ => by
 let e := S.orderEmbOfFin c; have j := e.injective
 have m w : (jN w).image e ∈ S.powersetCard r := qK.mpr ⟨image_subset_iff.mpr
  fun _ _ => orderEmbOfFin_mem .., (qJ _ j).trans (zC w)⟩
 change ∑ w ∈ shuffleFinset r s, _ = _; rw [extSeriesMul, sum_coe_sort_eq_attach]
 refine sum_bij (fun w _ => ⟨_, m w⟩) (by simp) (fun _ a _ k d => jZ a k (image_injective j
  (qR (·.1) d))) (fun ⟨A, k⟩ _ => ?_) fun w h => ?_
 · have t : ({i | e i ∈ A} : Finset _).image e = A := by
    rw [← filter_image (p := (· ∈ A)), io S c, filter_mem_eq_inter, inter_eq_right.mpr (qK.mp k).1]
   obtain ⟨w, p, q⟩ := sm (s := s) (by rw [← qJ _ j, t, (qK.mp k).2])
   exact ⟨w, p, Subtype.ext (by rw [q, t] : (jN w).image e = A)⟩
 have p := (qZ.mp h).2; have d : S \ (jN w).image e = (jN w)ᶜ.image e := by
  rw [← io S c, ← image_sdiff _ _ j, compl_eq_univ_sdiff]
 have g : (sign w : ℤ) = (-1) ^ wI (jN w) (jN w)ᶜ := by
  simp only [w.sign_eq_prod_prod_Ioi, prod_ite, prod_const_one, one_mul, prod_const, ← jW w,
   prod_pow_eq_pow_sum, ← card_sigma, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
   finsetInvCount]
  refine qR _ <| card_bij' (fun q _ => (w q.1, w q.2)) (fun q _ => ⟨w.symm q.1, w.symm q.2⟩)
   (fun ⟨a, o⟩ => ?_) (fun ⟨_, _⟩ k => by
    simp only [qZ, mem_product, mem_image, mem_univ, true_and] at k
    rcases k with ⟨⟨⟨i, rfl⟩, j, rfl⟩, l⟩; simp [qL i j, l.le]) (by simp) (by simp)
  cases a using Fin.addCases <;> cases o using Fin.addCases <;> simp only [mem_sigma, mem_univ, qZ,
   mem_Ioi, mem_product, mem_image, true_and, not_lt, (qL ..).not_gt, false_and,
   p.1.le_iff_le, p.2.le_iff_le]
  exacts [fun k => by simp only [Fin.lt_def, Fin.le_def, Fin.val_castAdd] at k; omega,
   fun k => ⟨⟨⟨_, rfl⟩, _, rfl⟩, k.2.lt_of_ne (w.injective.ne (qL ..).ne')⟩, False.elim,
   fun k => by simp only [Fin.lt_def, Fin.le_def, Fin.val_natAdd] at k; omega]
 dsimp [altFormToSeries]; rw [← orderEmbOfFin_unique (qK.mp (m w)).2 (by simp)
  (e.strictMono.comp p.1), ← orderEmbOfFin_unique (jS ⟨S, c⟩ ⟨_, m w⟩) (by simp [d, ← jW])
  (e.strictMono.comp p.2), d, ii e.strictMono, g]; rfl
end
section
variable {F V I : Type u} [CommRing F] [AddCommGroup V] [Module F V]
private noncomputable abbrev uB (I : Type u) : Basis I F (I →₀ F) := Finsupp.basisSingleOne
private noncomputable abbrev uP {m} (v : Fin m -> V) := Finsupp.linearCombination F (v ∘ ULift.down)
private noncomputable def sV {m n} (v : Fin m -> V) (f : AltForm F V n) :=
 altFormToSeries (uB (F := F) (ULift.{u} (Fin m))) n (f.compLinearMap (uP v))
private lemma uE {n} (f : AltForm F V n) (v : Fin n -> V) : sV v f ⟨univ, by simp⟩ = f v :=
 qR f <| funext fun i => by
  change uP v (uB _ (univ.orderEmbOfFin _ i)) = _
  rw [← orderEmbOfFin_unique (f := .up) (by simp) (by simp) fun _ _ l => l]; simp [uP, uB]
private lemma wC {W : Type u} [AddCommGroup W] [Module F W] {r t} (l : W →ₗ[F] V) (p : AltForm F V
 r) (q : AltForm F V t) : (shuffleWedge p q).compLinearMap l = shuffleWedge (p.compLinearMap l)
 (q.compLinearMap l) := AlternatingMap.ext fun _ => rfl
lemma afx : GAl (AltForm F V) (altConst F V) shuffleWedge := by
 have k {i j x y} (h : i = j) (e : ∀ v : Fin j → V, wB i (sV (F := F) v x) = wB j (sV v y)) : wB i x
  = wB j y := by
  cases h; exact qR _ (AlternatingMap.ext fun v => (uE x v).symm.trans ((vF (eq_of_heq
  (Sigma.mk.inj (e v)).2) _).trans (uE y v)))
 have w {m r t} (v : Fin m → V) (p : AltForm F V r) (q : AltForm F V t) :
  sV v (shuffleWedge p q) = vJ (sV v p) (sV v q) := by unfold sV; rw [wC]; exact aW ..
 have g {m r t} v p q := qR (wB (r + t)) (w (m := m) v p q)
 have c {m} (v : Fin m → V) r : sV v (altConst F V r) = fun _ => r := rfl
 have l {m n} (v : Fin m → V) (r : F) (p : AltForm F V n) : wB n (r • sV v p) = wB n (sV v (r • p))
  := qR _ (map_smul (altFormToSeries _ n) r _).symm
 exact ⟨fun _ _ _ => by ext; simp [shuffleWedge, wA, mul_add, vD],
  fun _ _ _ => by ext; simp [shuffleWedge, wA, add_mul, vD],
  fun r x => k (zero_add _) fun v =>
   ((g v _ x.2).trans (c v r ▸ esx.2.2.1 r ⟨x.1, sV v x.2⟩)).trans (l v r x.2),
  fun r x => k (add_zero _) fun v =>
   ((g v x.2 _).trans (c v r ▸ esx.2.2.2.1 r ⟨x.1, sV v x.2⟩)).trans (l v r x.2),
  fun x y z => k (add_assoc ..) fun v => by
   rw [g, w, g, w]; exact esx.2.2.2.2 ⟨x.1, sV v x.2⟩ ⟨y.1, sV v y.2⟩ ⟨z.1, sV v z.2⟩⟩
section
variable (F V)
instance instGOneAltForm : GOne (AltForm F V) := ⟨altConst F V 1⟩
instance instGMulAltForm : GMul (AltForm F V) := ⟨shuffleWedge⟩
instance instGRingAltForm : GRing (AltForm F V) := mR afx rfl
instance instAddCommGroupAltForm (n : ℕ) : AddCommGroup (AltForm F V n) :=
 AlternatingMap.instAddCommGroup
/-- Al. -/
abbrev AltAlgebra : Type u := ⨁ n : ℕ, AltForm F V n
instance instAlgebraAltForm : Algebra F (AltAlgebra F V) :=
 .ofModule (fun c x y => (dm afx c x y).1) fun c x y => (dm afx c x y).2
end
/-- Eq. -/
noncomputable def altAlgebraEquivSeries [LinearOrder I] (b : Basis I F V) :
 AltAlgebra F V ≃ₐ[F] CompletedExteriorSeries F I :=
 dE (fun n => .ofBijective (altFormToSeries b n) (altFormToSeries_bijective b n)) (aW b) fun r =>
  (map_smul _ r 1).trans (congrArg _ (lo _ _))
private noncomputable def aP {W : Type u} [AddCommGroup W] [Module F W] (f : W →ₗ[F] V) :
 AltAlgebra F V →ₐ[F] AltAlgebra F W :=
 let L n : AltForm F V n →ₗ[F] AltForm F W n := ⟨⟨(·.compLinearMap f), fun _ _ => rfl⟩,
  fun _ _ => rfl⟩; .ofLinearMap (lmap L) (lo L _) (dl L fun _ _ => rfl)
private noncomputable def aV {m} (v : Fin m -> V) :=
 (altAlgebraEquivSeries (uB (F := F) (ULift.{u} (Fin m)))).toAlgHom.comp (aP (uP v))
private lemma aO {m n} (v : Fin m -> V) (f : AltForm F V n) : aV v (of _ n f) = of _ n (sV v f) :=
 (qR (lmap _) (lo _ f)).trans (lo _ _)
private lemma aZ {x y : AltAlgebra F V} (h : ∀ n (v : Fin n -> V), aV v x = aV v y) : x = y :=
 DFinsupp.ext fun n => AlternatingMap.ext fun v => (uE (x n) v).symm.trans ((vF (qR (· n) (h n
 v)) _).trans (uE (y n) v))
private lemma kT [vP I] {r s} (f : qE F I r) (g : qE F I s) {A S : Finset I}
 (m : A ∈ S.powerset) :
 (-1 : ℤ) ^ wI (S \ A) (S \ (S \ A)) • (xE g (S \ A) * xE f (S \ (S \ A))) =
 (-1 : ℤ) ^ (r * s) • (-1 : ℤ) ^ wI A (S \ A) • (xE f A * xE g (S \ A)) := by
 rw [qG (qB.mp m), show (-1 : ℤ) ^ wI (S \ A) A =
  (-1) ^ (#A * #(S \ A)) * (-1) ^ wI A (S \ A) by
  rw [← card_product, ← card_filter_add_card_filter_not (fun q => q.2 < q.1), pow_add, vH,
   ← finsetInvCount, card_bij' (fun q _ => q.swap) (fun q _ => q.swap)
   (t := {q ∈ (S \ A) ×ˢ A | q.2 < q.1}) (by simp [lt_iff_le_and_ne]; grind) (by grind) (by simp)
   (by simp), ← finsetInvCount, mul_left_comm, ← pow_add, ← two_mul, pow_mul]; simp]
 by_cases a : #A = r <;> by_cases b : #(S \ A) = s <;> simp [xE, a, b, mul_comm (g _), mul_smul]
private lemma xK [vP I] {r s} (f : qE F I r) (g : qE F I s) : of _ s g * of _
 r f = (-1 : ℤ) ^ (r * s) • (of _ r f * of _ s g) := by
 have d {S : Finset I} A (m : A ∈ S.powerset) := qG (qB.mp m)
 rw [vO, vO]; refine (qU <| gE (A := qE F I)
  xE jI (add_comm s r) (y := fun S => (-1 : ℤ) ^ (r * s) • vJ f g S) <| funext fun S =>
  if h : #S = r + s then by
   have h' : #S = s + r := add_comm r s ▸ h
   rw [xE, xE, dif_pos h', dif_pos h]; change vJ g f _ = _
   rw [xM _ _ h', xM _ _ h, eM, eM, smul_sum]
   exact sum_bij' (fun A _ => S \ A) (fun A _ => S \ A) (by simp) (by simp) d d fun A m => by
    simpa only [d A m] using kT f g (qB.mpr (sdiff_le : S \ A ⊆ S))
  else by simp [xE, h, show #S ≠ s + r by omega]).trans ?_
 rcases neg_one_pow_eq_or ℤ (r * s) with q | q <;> [simp only [q, one_zsmul];
  simp only [q, neg_one_zsmul, ← map_neg (of (qE F I) (r + s))]] <;> rfl
/-- Cm. -/
theorem altAlgebra_of_mul_of_comm {r s : ℕ} (α : AltForm F V r) (β : AltForm F V s) : of (AltForm F
 V) s β * of (AltForm F V) r α = (-1 : ℤ) ^ (r * s) • (of (AltForm F V) r α * of (AltForm F V) s β)
 :=
 aZ fun _ _ => by simp only [map_mul, map_zsmul, aO]; exact xK ..
private lemma xQ [vP I] {n} (hn : Odd n) (f : qE F I n) :
 (of _ n f) ^ 2 = 0 := by
 rw [sq, vO, ← map_zero (of _ (n + n))]; exact qR _ <| funext fun ⟨S, c⟩ =>
  (xM _ _ c).trans <| sum_involution (fun A _ => S \ A) (fun _ m => by
   rw [kT f f m, (hn.mul hn).neg_one_pow]; simp) (fun A _ z e => z <| by
   simp [show A = ∅ by ext; grind, xE, hn.pos.ne]) (by simp) fun _ m => qG (qB.mp m)
/-- Sq. -/
theorem altAlgebra_odd_sq_zero {n : ℕ} (hn : Odd n) (α : AltForm F V n) :
 (of (AltForm F V) n α) ^ 2 = 0 := aZ fun _ _ => by rw [map_pow, map_zero, aO, xQ hn]
section
variable (p : ℕ) [hp : Fact p.Prime] [CharP F p]
private lemma wS {t : Type*} {R} [Ring R] [CharP R p] (S : Finset t) (f : t -> R)
 (c : ∀ i ∈ S, ∀ w, Commute (f i) w) (d : ∀ i ∈ S, f i ^ p = 0) : (∑ i ∈ S, f i) ^ p = 0 := by
 induction S using cons_induction <;> simp_all [add_pow_char_of_commute, hp.1.ne_zero]
private lemma wZ {R} [Ring R] {w : R} (e : w * w = 0) : w ^ p = 0 := by
 rw [← Nat.add_sub_cancel' hp.1.two_le, pow_add, sq, e, zero_mul]
private lemma wO [vP I] {r} (h : Even r) (f : qE F I r) (w) : Commute (of _ r f) w :=
 DirectSum.induction_on w (.zero_right _) (fun s _ => by
  change _ = _; rw [xK f, (h.mul_right s).neg_one_pow, one_smul]) fun _ _ => .add_right
omit hp in
private lemma wK [vP I] : CharP (qC F I) p := charP_of_injective_algebraMap (R := F)
 (fun _ _ e => by
  simpa [qH, vA, show (1 : qC F I) 0 = fun _ => 1 from vS ..] using vF (qR (· 0) e) ⟨∅, rfl⟩) p
private lemma wE [Finite I] [vP I] {r} (h : Even r) (n : r ≠ 0) (f : qE F I r) :
 of _ r f ^ p = 0 := by
 cases nonempty_fintype I; have := wK (F := F) (I := I) p
 rw [← univ_sum_single f, ← lof_eq_of F, map_sum, vN rfl fun _ _ => lof_eq_of F ..]
 refine wS p univ _ (fun _ _ => wO h _) fun A _ => wZ p ?_
 rw [vO, ← map_zero (of (qE F I) (r + r))]; refine qR _ <| funext fun _ => vW fun _ _ => ?_
 simp only [Pi.single_apply]; split_ifs with c d <;> [exact (n <| A.2.symm.trans <| card_eq_zero.mpr
  <| by have := qR (·.1) c; have := qR (·.1) d; ext; grind).elim; simp; simp; simp]
private lemma wP [Finite I] [vP I] (y : qC F I) (hy : y 0 = 0) : y ^ p = 0 := by
 classical
 have := wK (F := F) (I := I) p
 rw [← sum_support_of y, ← sum_filter_add_sum_filter_not _ Even, add_pow_char_of_commute _
  (.sum_left _ _ _ fun _ h => wO (qZ.mp h).2 _ _), wS p _ _ (fun _ h => wO (qZ.mp h).2 _) fun r h =>
  if n : r = 0 then by subst n; simp [hy, hp.1.ne_zero] else wE p (qZ.mp h).2 n _, zero_add]
 refine wZ p ?_; rw [sum_mul_sum, ← sum_product']; exact sum_involution (fun q _ => q.swap)
  (fun q h => by
   simp only [mem_product, qZ, Nat.not_even_iff_odd] at h; dsimp
   rw [xK (y q.1), (h.1.2.mul h.2.2).neg_one_pow, neg_one_zsmul, add_neg_cancel])
  (fun _ _ w e => w <| by
   rw [← (Prod.mk.inj e).1, ← sq]; exact xQ (by simp_all [Nat.not_even_iff_odd]) _)
  (by simp +contextual [Prod.swap]) fun _ _ => rfl
private lemma pP (x : AltAlgebra F V) (hx : x 0 = 0) : x ^ p = 0 := aZ fun _ v => by
 rw [map_pow, map_zero]; exact wP p _ (show sV v (x 0) = 0 by simp [sV, hx])
/-- Pw. -/
theorem altAlgebra_even_pow_prime_zero {n : ℕ} (hn : Even n) (hpos : 0 < n) (α : AltForm F V n) :
 of (AltForm F V) n α ^ p = 0 := by cases hn; exact pP p _ (of_eq_of_ne _ _ _ hpos.ne)
end
/-- Np. -/
theorem altAlgebra_pos_isNilpotent_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP F p]
 (x : AltAlgebra F V) (hx : x 0 = 0) : IsNilpotent x := ⟨p, pP p x hx⟩
/-- Sq. -/
theorem altAlgebra_charTwo_pos_sq_zero [CharP F 2] (x : AltAlgebra F V) (hx : x 0 = 0) :
 x ^ 2 = 0 := @pP F V _ _ _ 2 ⟨Nat.prime_two⟩ _ x hx
end
private theorem bB {F V : Type u} [Field F] [AddCommGroup V]
 [Module F V] [Module.Finite F V] (L : List (AltAlgebra F V)) (hL : ∀ x ∈ L, x 0 = 0)
 (hlen : Module.finrank F V < L.length) : L.prod = 0 := by
 let rec g : ∀ M : List (AltAlgebra F V), (∀ x ∈ M, x 0 = 0) -> ∀ k < M.length, M.prod k = 0
  | [], _, _, h => by simp at h
  | x :: M, h, _, l => by
   classical rw [List.prod_cons, mul_eq_sum_support_ghas_mul, qF]
   refine vW fun p m => of_eq_of_ne (β := AltForm F V) _ _ _ fun _ => ?_
   simp only [mem_product, DFinsupp.mem_support_toFun] at m; exact m.2 <| g M (by simp_all) _
    (by have := mt (fun z : p.1 = 0 => z ▸ h x (.head _)) m.1; simp at l; omega)
 exact DFinsupp.ext fun k => if h : k < L.length then g L hL k h else (altFormToSeries_bijective
  ((Module.finBasis F V).reindex Equiv.ulift.symm) k).1 <| funext fun S => absurd S.2 (by
  have := S.1.card_le_univ; simp [Fintype.card_ulift] at this; omega)
/-- Linear order on `ULift Nat`. -/
instance instLinearOrderULiftNat : LinearOrder (ULift.{u} ℕ) :=
 LinearOrder.lift' ULift.down ULift.down_injective
private lemma sD (A B : Finset qN) :
 @SDiff.sdiff _ (@instSDiff _ instLinearOrderULiftNat.toDecidableEq) A B = A \ B := by
 congr!
section
variable (F : Type u) [CommRing F]
/-- Dp. -/
noncomputable def symplecticDivPowSeries (m : ℕ) : ExteriorSeriesTerm F (ULift.{u} ℕ) (2 * m) := fun
 S => if ∀ x ∈ S.1, (⟨if Even x.down then x.down + 1 else x.down - 1⟩ : ULift.{u} ℕ) ∈ S.1 then 1
 else 0
/-- Sy. -/
noncomputable def symplecticSeries : CompletedExteriorSeries F (ULift.{u} ℕ) :=
 of (ExteriorSeriesTerm F (ULift.{u} ℕ)) 2 (symplecticDivPowSeries F 1)
/-- Pw. -/
theorem symplecticSeries_pow (m : ℕ) : (symplecticSeries F) ^ m = (m.factorial : F) •
 of (ExteriorSeriesTerm F (ULift.{u} ℕ)) (2 * m) (symplecticDivPowSeries F m) := by
 let t (x : qN) : qN := ⟨if Even x.1 then x.1 + 1 else x.1 - 1⟩
 have p x : t (t x) = x ∧ (Even (t x).1 ↔ ¬Even x.1) := by
  simp only [t, ULift.ext_iff, Nat.even_iff]; split_ifs <;> omega
 let K (S : Finset _) := ∀ x ∈ S, t x ∈ S; let r x : Finset _ := {x, t x}
 have sP n X : xE (symplecticDivPowSeries F n) X = if #X = 2 * n ∧ K X then 1 else 0 := by
  dsimp [xE, symplecticDivPowSeries, K, t]; split_ifs <;> tauto
 have k x : #(r x) = 2 ∧ K (r x) := ⟨card_pair fun _ => by have := (p x).2; grind,
  fun _ m => by have := (p x).1; simp [r] at m ⊢; grind⟩
 induction m with
 | zero => simpa [DirectSum.one_def] using qR (of _ 0) (funext fun S =>
   (if_pos (by simp [card_eq_zero.mp S.2])).symm)
 | succ m I =>
  have d : 2 + 2 * m = 2 * m.succ := by omega
  rw [pow_succ', I, (dm esx ..).2, symplecticSeries, vO, Nat.factorial_succ, Nat.cast_mul,
   mul_comm _ (m.factorial : F), mul_smul, show (m.succ : F) • of _ _ _ = of _ _ (_ • _) by
   rw [← lof_eq_of F, ← lof_eq_of F, map_smul]]; congr 1
  refine qU <| gE (A := qE F _) xE jI d <| funext fun S =>
   if Z : #S = 2 + 2 * m then ?_ else by simp [xE, Z, show #S ≠ 2 * m.succ by omega]
  simp only [xE, dif_pos Z, dif_pos (d ▸ Z), Pi.smul_apply, smul_eq_mul]
  change vJ _ _ _ = (m.succ : F) * if K S then 1 else 0
  rw [xM _ _ Z, eM]; simp_rw [sD, sP, mul_one]; split_ifs with o
  · let E := S.filter (Even ·.1); have u {x} (h : x ∈ E) : r x ⊆ S := by
     have := (qZ.mp h).1; simp [r, insert_subset_iff]; grind
    have c := (card_filter_add_card_filter_not (s := S) (Even ·.1)).trans Z
    rw [card_bij' (fun x _ => t x) (fun x _ => t x) (t := E)
     (fun x z => qZ.mpr ⟨o x (qZ.mp z).1, (p x).2.mpr (qZ.mp z).2⟩)
     (fun x z => qZ.mpr ⟨o x (qZ.mp z).1, by simp [(p x).2, (qZ.mp z).2]⟩)
     (by simp [p]) (by simp [p])] at c; change #E + #E = _ at c
    rw [mul_one, ← sum_filter_of_ne (p := fun A => #A = 2 ∧ K A) (by intro _ _; split_ifs <;>
     simp_all), show (m.succ : F) = ∑ _ ∈ E, 1 by simp [show #E = m + 1 by omega]]
    refine (sum_bij (fun x _ => r x) (fun x h => by simp [u h, (k x).1, show K _ from (k x).2])
     (fun x a y b e => by
      rcases mem_insert.mp (e ▸ mem_insert_self x _ : x ∈ r y) with rfl | m; · rfl
      rw [mem_singleton.mp m] at a; have := (p y).2; simp [E] at a b; tauto) (fun _ h => by
      rcases qZ.mp h with ⟨_, c, q⟩; obtain ⟨a, _, _, rfl⟩ := card_eq_two.mp c
      have := q a (by simp); have := p a; exact ⟨if Even a.1 then a else t a,
       by simp [E] at *; grind, by ext; simp [r]; grind⟩) fun x h => ?_).symm
    rw [Even.neg_one_pow ⟨#{y ∈ S \ r x | y < x}, by
     rw [← two_mul, ← (k x).1, ← card_product, wI, finsetInvCount]; congr 1; ext ⟨_, _⟩
     simp only [qZ, mem_product, mem_sdiff, r, t, (qZ.mp h).2, ↓reduceIte, mem_insert,
      mem_singleton,
      ULift.ext_iff, show ∀ a b : qN, a < b ↔ a.1 < b.1 from fun _ _ => Iff.rfl]; grind⟩, one_zsmul,
     if_pos (k x), if_pos ⟨by simp [card_sdiff_of_subset (u h), Z, (k x).1], fun y m =>
      let ⟨a, n⟩ := mem_sdiff.mp m; mem_sdiff.mpr ⟨o y a, fun z => n ((p y).1 ▸ (k x).2 _ z)⟩⟩,
     mul_one]
  · rw [mul_zero]; refine vW fun A h => smul_eq_zero_of_right _ ?_
    split_ifs with q w <;> [exact (o fun x z => if c : x ∈ A then qB.mp h (q.2 x c) else
      (mem_sdiff.mp (w.2 x (mem_sdiff.mpr ⟨z, c⟩))).1).elim; simp; simp; simp]
variable [Nontrivial F]
/-- Nz. -/
theorem symplecticDivPowSeries_ne_zero (m : ℕ) : symplecticDivPowSeries F m ≠ 0 := fun h =>
 one_ne_zero <| (if_pos (by rintro ⟨_⟩ k; simp only [mem_image, mem_range, ULift.up.injEq,
  exists_eq_right, Nat.even_iff] at k ⊢; split_ifs <;> omega)).symm.trans <|
  vF h ⟨(range (2 * m)).image .up, by simp [qJ _ ULift.up_injective]⟩
/-- Pd. -/
theorem extSeries_unbounded_products (N : ℕ) : ∃ f : Fin N → CompletedExteriorSeries F (ULift.{u}
 ℕ), (∀ i : Fin N, f i 0 = 0) ∧ (List.ofFn f).prod ≠ 0 :=
 let L : List qN := (List.range N).map .up
 have p : L.Pairwise (· < ·) := by simpa [L, List.pairwise_map] using List.pairwise_lt_range
 let g a : qC F _ := of _ 1 fun S => if S.1 = {a} then 1 else 0
 ⟨fun i => g ⟨i.1⟩, fun _ => of_eq_of_ne _ _ _ zero_ne_one, fun h => one_ne_zero (α := F) <| by
  rw [show (List.ofFn fun i : Fin N => g ⟨i.1⟩) = L.map g from List.ext_getElem (by simp [L])
   fun _ _ _ => by simp [L]] at h; dsimp only [g] at h; rw [xP F _ L p] at h
  simpa [vS] using vF (qR (· L.length) h) ⟨_, List.toFinset_card_of_nodup (p.imp ne_of_lt)⟩⟩
end
section
variable (F : Type u) [Field F]
/-- Nn. -/
theorem symplecticSeries_not_isNilpotent [CharZero F] : ¬ IsNilpotent (symplecticSeries F) :=
 fun ⟨m, h⟩ => symplecticDivPowSeries_ne_zero F m <| by
  simpa [symplecticSeries_pow, vA, vS, Nat.factorial_ne_zero] using qR (· (2 * m)) h
/-- Pw. -/
theorem symplecticSeries_pow_pred_prime_ne_zero (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
 (symplecticSeries F) ^ (p - 1) ≠ 0 := fun h => symplecticDivPowSeries_ne_zero F _ <|
 (smul_eq_zero.mp (by
  simpa [symplecticSeries_pow, vA, vS] using qR (· (2 * (p - 1))) h)).resolve_left fun c =>
  (Nat.sub_lt hp.1.pos one_pos).not_ge
  (hp.1.dvd_factorial.mp ((CharP.cast_eq_zero_iff F p _).mp c))
end
/-- Dl. -/
def altOfDual {F V : Type u} [CommRing F] [AddCommGroup V] [Module F V] (φ : Dual F V) :
 AltForm F V 1 := .ofSubsingleton F V F (0 : Fin 1) φ
/-- Mp. -/
noncomputable def exteriorDualToAlt (F V : Type u) [CommRing F] [AddCommGroup V] [Module F V] :
 ExteriorAlgebra F (Dual F V) →ₐ[F] AltAlgebra F V := ExteriorAlgebra.lift F ⟨lof F ℕ (AltForm F V)
 1 ∘ₗ ⟨⟨altOfDual, fun _ _ => AlternatingMap.ext fun _ => rfl⟩, fun _ _ => AlternatingMap.ext fun _
 => rfl⟩, fun _ => (sq _).symm.trans (altAlgebra_odd_sq_zero odd_one _)⟩
section
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
private theorem aN (hinf : ¬ Module.Finite F V) : ∃ (proj : AltAlgebra F
 V →ₐ[F] CompletedExteriorSeries F (ULift.{u} ℕ)) (emb : CompletedExteriorSeries F (ULift.{u} ℕ)
 →ₐ[F] AltAlgebra F V), (∀ x, proj (emb x) = x) ∧ (∀ (n : ℕ) (x : AltAlgebra F V), (proj x) n = 0 →
 True) ∧ (∀ (n : ℕ) (f : ExteriorSeriesTerm F (ULift.{u} ℕ) n), ∃ α : AltForm F V n, emb (of _ n f)
 = of _ n α) ∧ ∀ (n : ℕ) (α : AltForm F V n), ∃ f : ExteriorSeriesTerm F (ULift.{u} ℕ) n, proj (of _
 n α) = of _ n f := by
 classical
 let b := Basis.ofVectorSpace F V; let d := uB (F := F) qN
 let I := Basis.ofVectorSpaceIndex F V; have := not_finite_iff_infinite.mp fun _ : Finite I =>
  hinf (.of_basis b); let e := Infinite.natEmbedding I; let q := altAlgebraEquivSeries d
 let i := d.constr F (b ∘ e ∘ ULift.down)
 let r := b.constr F fun j => if h : ∃ k, e k = j then d ⟨h.choose⟩ else 0
 exact ⟨q.toAlgHom.comp (aP i), (aP r).comp q.symm.toAlgHom, fun x => (qR q
  (show aP i (aP r (q.symm x)) = q.symm x from DFinsupp.ext fun n => AlternatingMap.ext fun v =>
   qR (q.symm x n) (funext fun k => DFunLike.congr_fun (d.ext fun ⟨_⟩ => by simp [i, r] :
    r ∘ₗ i = .id) (v k)))).trans (q.apply_symm_apply x), fun _ _ _ => ⟨⟩,
  fun _ _ => ⟨_, (qR (aP r) (lo _ _)).trans (lo _ _)⟩,
  fun _ _ => ⟨_, (qR (lmap _) (lo _ _)).trans (lo _ _)⟩⟩
private lemma eQ {I : Type u} [vB I] [vP I] (u : AltAlgebra F V →ₐ[F] qC F I) (w : I -> Dual F V)
 (h : ∀ j, u (of _ 1 (altOfDual (w j))) = of _ 1 fun T => if T.1.orderEmbOfFin T.2 0 = j then 1
  else 0) (K : List I) (p : K.Pairwise (· < ·)) {S} (e : K.toFinset = S) :
 u (exteriorDualToAlt F V ((K.map (.ι F ∘ w)).prod)) =
  of _ #S fun T => if T.1 = S then 1 else 0 := by
 subst e; simp only [map_list_prod, List.map_map]; rw [List.map_congr_left fun j _ =>
  (show (u ∘ exteriorDualToAlt F V ∘ .ι F ∘ w) j = _ from qR u ((ExteriorAlgebra.lift_ι_apply
  ..).trans (lof_eq_of F ..))).trans <| (h j).trans <|
  qR _ (funext fun T => show _ = if T.1 = {j} then 1 else 0 by
   obtain ⟨_, _⟩ := card_eq_one.mp T.2; have := orderEmbOfFin_mem T.1 T.2 0
   simp_all), xP F I K p, List.toFinset_card_of_nodup (p.imp ne_of_lt)]
private lemma eS [Module.Finite F V] : Surjective (exteriorDualToAlt F V) := fun y => by
 let b := (Module.finBasis F V).reindex Equiv.ulift.symm; let q := altAlgebraEquivSeries b
 let E := exteriorDualToAlt F V; change y ∈ E.range; rw [← q.symm_apply_apply y]
 refine DirectSum.induction_on (q y) (by simp) (fun _ f => ?_) fun _ _ a d =>
  map_add q.symm _ _ ▸ add_mem a d
 rw [show f = ∑ S, f S • fun T => if T.1 = S.1 then 1 else 0 by
  ext; simp [← Subtype.ext_iff], ← lof_eq_of F, map_sum, map_sum]
 refine sum_mem fun ⟨S, c⟩ _ => ?_; subst c; rw [map_smul, map_smul, lof_eq_of]
 exact Subalgebra.smul_mem _ (show _ ∈ E.range from ⟨_, q.injective <| (eQ q.toAlgHom b.coord
  (fun _ => (lo _ _).trans <| qR _ <| funext fun _ => by
    simp [altOfDual, altFormToSeries, single_apply]) _ S.sortedLT_sort.pairwise
  (sort_toFinset ..)).trans (q.apply_symm_apply _).symm⟩) _
variable (F V) in
/-- Ij. -/
theorem exteriorDualToAlt_injective : Injective (exteriorDualToAlt F V) := by
 open ExteriorAlgebra in classical
 refine (injective_iff_map_eq_zero _).mpr fun x X => ?_
 let B := Basis.ofVectorSpace F (Dual F V)
 let A (s : Finset (Basis.ofVectorSpaceIndex F (Dual F V))) := adjoin F (ι F ∘ B '' s)
 have o {a b} (h : a ⊆ b) : A a ≤ A b := adjoin_mono fun _ ⟨i, k, e⟩ => ⟨i, h k, e⟩
 obtain ⟨s, U⟩ : ∃ s, x ∈ A s := ExteriorAlgebra.induction (fun _ => ⟨∅, Subalgebra.algebraMap_mem
  ..⟩) (fun u => ⟨(B.repr u).support, by
   nth_rw 2 [← B.linearCombination_repr u]
   rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum (ι F)]
   exact sum_mem fun i m => by
    rw [map_smul]; exact (A _).smul_mem (subset_adjoin ⟨i, m, rfl⟩) _⟩)
  (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, mul_mem (o vU p) (o qO q)⟩)
  (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, add_mem (o vU p) (o qO q)⟩) x
 let e : ULift.{u} (Fin #s) ≃ s := .trans .ulift s.equivFin.symm; let b i := B (e i)
 let g (L : List _) (S : Finset _) := ((L.filter (· ∈ S)).map (ι F ∘ b)).prod
 let rec K i : ∀ L, L.Nodup → i ∈ L → ∀ S, ∃ r : F, ι F (b i) * g L S = r • g L (insert i S)
  | j :: L, d, m, S => by
   have c T : g (j :: L) T = if j ∈ T then ι F (b j) * g L T else g L T := by
    by_cases h : j ∈ T <;> simp [g, h]
   rcases List.nodup_cons.mp d with ⟨u, d⟩; rw [c, c]; obtain rfl | n := eq_or_ne i j
   · rw [if_pos (mem_insert_self ..)]; split_ifs; · exact ⟨0, by simp [← vH]⟩
     exact ⟨1, by
      simp only [one_smul, g]; congr 3
      exact List.filter_congr fun x k => by simp [show x ≠ i from fun z => u (z ▸ k)]⟩
   · obtain ⟨r, q⟩ := K i L d (by simpa [n] using m) S; simp only [mem_insert, n.symm, false_or]
     split_ifs; exacts [⟨-r, by rw [← vH, eq_neg_of_add_eq_zero_left (ι_add_mul_swap ..), neg_mul,
      vH, q, mul_smul_comm, neg_smul]⟩, ⟨r, q⟩]
 let L := (univ : Finset (ULift.{u} (Fin #s))).sort (· ≤ ·)
 have P : L.Pairwise (· < ·) := univ.sortedLT_sort.pairwise
 let f := g L; let M := span F (Set.range f)
 obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun F).mp <| mul_one x ▸ (show ∀ z ∈ M, x * z ∈ M
  from adjoin_induction (fun _ ⟨a, k, z⟩ _ hy => z ▸ span_induction (fun _ ⟨S, h⟩ => by
    obtain ⟨r, q⟩ := K (e.symm ⟨a, k⟩) _ (P.imp ne_of_lt) (by simp [L]) S
    simp only [b, apply_symm_apply] at q; rw [← h]; exact q ▸ M.smul_mem r (subset_span ⟨_, rfl⟩))
    (by simp) (fun _ _ _ _ p q => by simpa [mul_add] using add_mem p q)
    (fun _ _ _ p => by simpa [mul_smul_comm] using M.smul_mem _ p) hy)
   (fun r _ h => by simpa [Algebra.smul_def] using M.smul_mem r h)
   (fun _ _ _ _ p q _ h => by simpa [add_mul] using add_mem (p _ h) (q _ h))
   (fun _ _ _ _ p q _ h => by simpa [vH] using p _ (q _ h)) U) 1 (subset_span ⟨∅, by simp [f, g]⟩)
 let W := span F (Set.range b); have := Module.Finite.span_of_finite F (Set.finite_range b)
 choose v H using fun j => W.subtype.flip_surjective_iff₁.mpr
  Subtype.val_injective ⟨⟨fun x : W => B.coord (e ⟨j⟩) x.1, by simp⟩, by simp⟩
 have E T : aV v (exteriorDualToAlt F V (f T)) = of _ #T fun R => if R.1 = T then 1 else 0 :=
  eQ (aV v) b (fun j => (aO v _).trans <| qR _ <| funext fun R => by
    simpa [sV, altOfDual, altFormToSeries, uP] using (DFunLike.congr_fun
     (H (R.1.orderEmbOfFin R.2 0).1) ⟨_, subset_span ⟨j, rfl⟩⟩).trans (by
     split_ifs with q <;> [simp [q, b]; simp [b, Ne.symm q]])) _
  (P.filter _) (by ext; simp [L])
 have z := (qR (aV v) X).trans (map_zero _)
 rw [map_sum, map_sum, vN rfl fun T _ => by rw [map_smul, map_smul, E]] at z
 refine Fintype.sum_eq_zero _ fun S => ?_; have z := vF (qR (· #S) z) ⟨S, rfl⟩
 rw [qF, Finset.sum_apply, vL S (fun T _ n => by
  rw [vA]; generalize #T = a; rcases eq_or_ne a #S with rfl | d
  exacts [by simp [n.symm], by simp [of_eq_of_ne _ _ _ d.symm]]) (by simp), vA, vS] at z
 simp [show c S = 0 by simpa using z]
private lemma pN {W X : Type} [Fintype W] [Fintype X] (l : Fintype.card W < Fintype.card X)
 (p : X -> vM W F) : ¬Surjective fun (a : W -> F) x => MvPolynomial.eval a (p x) :=
 fun s => by
 open MvPolynomial in classical
 by_cases u : Finite F; · have := Fintype.ofFinite F; exact (Nat.pow_lt_pow_right
  Fintype.one_lt_card l).not_ge (by simpa using Fintype.card_le_of_surjective _ s)
 have := not_finite_iff_infinite.mp u
 let rec z : ∀ {m} (H : vM (Fin m) F), (∀ x, eval x H = 0) -> H = 0
  | 0, H, q => by rw [eq_C_of_isEmpty H] at q ⊢; simpa using q 0
  | m + 1, H, q => (finSuccEquiv F m).injective <| Polynomial.ext fun d => z _ fun x => by
   simpa [Polynomial.coeff_map] using qR (·.coeff d) (Polynomial.funext fun t => by
    simpa [eval_eq_eval_mv_eval'] using q (Fin.cons t x) : Polynomial.map (eval x) _ = 0)
 let q := Fintype.equivFin X; exact l.not_ge <| Nat.cast_le (α := Cardinal.{0}).mp <| by
  simpa using trdeg_le_of_injective (aeval (p ∘ q.symm)) ((injective_iff_map_eq_zero _).mpr
   fun H e => z H fun x => let ⟨a, h⟩ := s (x ∘ q); (qR (fun u : _ -> F => aeval u H) (funext
   fun i => by simpa using (vF h (q.symm i)).symm)).trans <|
   (AlgHom.congr_fun (comp_aeval (p ∘ q.symm) (aeval a)) H).symm.trans
   (by rw [AlgHom.comp_apply, e, map_zero]))
/-- Bj. -/
theorem exteriorDualToAlt_bijective_and_generation : (Bijective (exteriorDualToAlt F V) ↔
 Module.Finite F V) ∧ (adjoin F {z : AltAlgebra F V | ∃ α, z = of (AltForm F V) 1 α} = ⊤ ↔
 Module.Finite F V) ∧ ((∃ N : ℕ, adjoin F {z : AltAlgebra F V | ∃ d ≤ N, ∃ α, z = of (AltForm F V) d
 α} = ⊤) ↔ Module.Finite F V) := by
 open MvPolynomial in
 let G N := adjoin F {z : AltAlgebra F V | ∃ d ≤ N, ∃ f, z = of _ d f}
 have C (s : Surjective (exteriorDualToAlt F V)) : adjoin F {z | ∃ f, z = of _ 1 f} = ⊤ :=
  top_unique fun z _ => let ⟨x, e⟩ := s z; e ▸ adjoin_mono (by rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩)
  ((CliffordAlgebra.range_lift ..).le ⟨x, rfl⟩)
 have H (h : adjoin F _ = ⊤) : ∃ N, G N = ⊤ :=
  ⟨1, top_unique (h ▸ adjoin_mono fun _ k => ⟨1, le_rfl, k⟩)⟩
 suffices I : (∃ N, G N = ⊤) → Module.Finite F V from ⟨⟨I ∘ H ∘ C ∘ And.right, fun _ =>
  ⟨exteriorDualToAlt_injective F V, eS⟩⟩, ⟨I ∘ H, fun _ => C eS⟩, I, fun _ => H (C eS)⟩
 rintro ⟨N, hN⟩; by_contra h; obtain ⟨W, em, pe, _, _, j⟩ := aN h
 let D := N + 1; let B : Finset (Finset (Fin D)) := {J | 0 < #J ∧ #J ≤ N}
 have T (J : B) : J.1ᶜ ∈ B := by
  simp only [B, qZ, mem_univ, true_and, card_compl, vR, D]
  have := (qZ.mp J.2).2; omega
 let K k := 2 * k * #B + 1; have O {m : ℕ} := m.succ_pos
 let U k (x : Fin D → Fin (K k)) : vM (Bool × Fin k × Σ J : B, J.1 → Fin (K k)) F :=
  ∑ t, ∑ J : B, X (true, t, ⟨J, (x ·.1)⟩) * X (false, t, ⟨⟨J.1ᶜ, T J⟩, (x ·.1)⟩)
 choose y hy using fun k => not_forall.mp <| pN (by
  simpa [D, pow_succ', vH] using (Nat.mul_le_mul_left (2 * k) <| sum_le_card_nsmul univ
   (fun J : B => K k ^ #J.1) (K k ^ N) fun J _ => Nat.pow_le_pow_right O
   (qZ.mp J.2).2.2).trans_lt (by
    simp only [smul_eq_mul, card_univ, card_coe, ← vH]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos O N))) (U k)
 let E k (i : Fin D) (a : Fin (K k)) : qN := ⟨k.pair (a.1 + K k * i.1)⟩
 let M := span F {g : qE F qN D | ∃ X Y, (∀ A, ¬(0 < #A ∧ #A ≤ N) → X A = 0) ∧ g = (eM X Y ·.1)}
 have L {z} (hz : z ∈ G N) : ∀ v, v D ∈ M → (W z * v) D ∈ M := adjoin_induction
  (fun _ ⟨d, hd, a, e⟩ v hv => by
   classical
   obtain ⟨f, hf⟩ := j d a; rw [e, hf]; rcases eq_or_ne d 0 with rfl | _
   · rw [show f = f ⟨∅, rfl⟩ • 1 from funext fun S => (Subtype.ext (card_eq_zero.mp S.2) :
      S = ⟨∅, rfl⟩) ▸ (mul_one _).symm, ← lof_eq_of F, map_smul, lof_eq_of]
     simpa [← DirectSum.one_def, (dm (esx (F := F) (I := qN)) ..).1, vA] using M.smul_mem _ hv
   obtain ⟨r, c⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le hd)
   refine subset_span ⟨xE f, xE (v r), fun _ _ => dif_neg (by omega), funext fun ⟨S, s⟩ => ?_⟩
   conv_lhs => rw [← sum_support_of v, mul_sum, qF, vL r
    (fun _ _ _ => by rw [vO]; exact of_eq_of_ne _ _ _ (by omega))
    (fun h => by simp [DFinsupp.notMem_support_iff.mp h]), vO]
   revert s; rw [show D = d + r from c]; intro s; rw [vS]; exact xM _ _ s)
  (fun r _ h => by simpa [qH, (dm (esx (F := F) (I := qN)) ..).1, vA] using M.smul_mem r h)
  (fun _ _ _ _ p q _ h => by simpa [add_mul] using add_mem (p _ h) (q _ h))
  (fun _ _ _ _ p q _ h => by simpa [vH] using p _ (q _ h)) hz
 let R : qE F qN D := fun S => let e := S.1.orderEmbOfFin S.2
  y (e 0).1.unpair.1 fun i => ⟨(e i).1.unpair.2 % _, Nat.mod_lt _ O⟩
 obtain ⟨k, r, g, w⟩ := mem_span_set'.mp (show R ∈ M by
  simpa [pe, vS] using L (hN ▸ ⟨⟩ : em (of _ D R) ∈ G N) 1
   ((of_eq_of_ne 0 D _ N.succ_ne_zero : (1 : qC F qN) D = 0).symm ▸ M.zero_mem))
 choose X Y Z hg using fun t => (g t).2
 refine hy k ⟨fun ⟨b, t, J, u⟩ => let A := univ.image fun i => E k i.1 (u i)
  if b then r t * (-1) ^ wI J.1 J.1ᶜ * X t A else Y t A, funext fun x => ?_⟩
 let f i := E k i (x i); have Q : qD f := fun a b (l : a.1 < b.1) =>
  Nat.pair_lt_pair_right k (by nlinarith [(x a).2])
 have P J : #(J.image f) = #J := qJ _ Q.injective
 have c : #(univ.image f) = D := by simp [P]
 have o := (orderEmbOfFin_unique c (by simp) Q).symm
 refine (?_ : _ = (∑ t, r t • (g t).1) ⟨_, c⟩).trans <| (vF w _).trans <| by
  have e : (orderEmbOfFin _ c 0).1.unpair.1 = k := by simp [o, f, E]
  dsimp only [R]; rw [e]; congr 1; ext; simp [o, f, E, Nat.mod_eq_of_lt]
 simp only [U, map_sum, map_mul, eval_X, ↓reduceIte, Bool.false_eq_true, show ∀ J : Finset _,
  (univ.image fun i : J => E k i.1 (x i.1)) = J.image f by intro; ext; simp [f],
  Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg, eM, powerset_image,
  sum_image (image_injective Q.injective).injOn, vH, ← mul_sum]
 refine vN rfl fun t _ => qR (r t * ·) <| ((sum_coe_sort B fun J =>
  (-1) ^ wI J Jᶜ * (X t (J.image f) * Y t (Jᶜ.image f))).trans <|
  sum_subset (by simp) fun _ _ n => by
   rw [Z t _ (by simpa only [B, qZ, mem_univ, true_and, P] using n)]; simp).trans <|
  vN rfl fun _ _ => by
   rw [sD, ← image_sdiff _ _ Q.injective, ← compl_eq_univ_sdiff]; simp [wI, ii Q, zsmul_eq_mul]
end
section
open KaehlerDifferential (D span_range_derivation)
variable (k F : Type u) [Field k] [CommRing F] [Algebra k F]
/-- Md. -/
structure AltMultiderivation (n : ℕ) extends AlternatingMap k F F (Fin n) where
 map_update_mul' : ∀ (m : Fin n → F) (l : Fin n) (a b : F), toFun (update m l (a * b)) =
  a * toFun (update m l b) + b * toFun (update m l a)
lemma km {n} (f : AltForm F (Ω[F⁄k]) n) (m : Fin n → F) (l) (a b : F) :
 f (D k F ∘ update m l (a * b)) = a * f (D k F ∘ update m l b) + b * f (D k F ∘ update m l a) := by
 simp [comp_update, Derivation.leibniz]
/-- Mp. -/
noncomputable def altFormKaehlerToMultideriv (n : ℕ) (α : AltForm F (Ω[F⁄k]) n) : AltMultiderivation
 k F n := ⟨⟨(α.1.restrictScalars k).compLinearMap fun _ => (D k F).toLinearMap, fun _ _ _ h =>
 α.map_eq_zero_of_eq _ (congrArg (D k F) h)⟩, km k F α⟩
/-- Kd. -/
theorem altFormKaehlerToMultideriv_bijective (n : ℕ) :
 Bijective (altFormKaehlerToMultideriv k F n) := by
 let d := D k F; let M m := MultilinearMap F (fun _ : Fin m => Ω[F⁄k]) F
 have L (f : Ω[F⁄k] →ₗ[F] F) h := Derivation.liftKaehlerDifferential_unique f 0 (Derivation.ext h)
 have R {m} (g : M m) (S : Finset (Fin m)) :
  ∀ v, (∀ a : Fin m → F, g (fun i => if i ∈ S then d (a i) else v i) = 0) → g v = 0 :=
  S.cons_induction (fun _ h => by simpa using h 0) fun j _ _ i v h => by
   simpa using DFunLike.congr_fun (L (g.toLinearMap v j) fun x => i _ fun a => by
    convert h (update a j x) using 2; ext; simp [update_apply]; grind) (v j)
 have U {m} {p q : M m} (h : ∀ a, p (d ∘ a) = q (d ∘ a)) : p = q := MultilinearMap.ext fun v =>
  sub_eq_zero.mp <| R (p - q) univ v fun a => by simpa [comp_def] using sub_eq_zero.mpr (h a)
 let rec B : ∀ {m} (P : AltMultiderivation k F m), ∃ g : M m, ∀ a, g (d ∘ a) = P.1 a
  | 0, P => ⟨.constOfIsEmpty F _ (P.1 0), fun _ => qR P.1 (elim ..)⟩
  | m + 1, P => by
   choose f V using fun x => B ⟨P.1.curryLeft x, fun a l u w => by
    simpa [← Fin.cons_update] using P.2 (Fin.cons x a) l.succ u w⟩
   have : IsScalarTower k F (M m) := ⟨fun _ _ _ => MultilinearMap.ext fun _ => smul_assoc ..⟩
   let E : Derivation k F _ := .mk' ⟨⟨f, fun _ _ => U fun _ => by simp [V]⟩, fun _ _ => U
    fun _ => by simp [V]⟩ fun x y => U fun a => by
    have q z : P.1.curryLeft z a = P.1 (update (Fin.cons 0 a) 0 z) :=
     qR P.1 (funext (Fin.cases rfl fun _ => rfl))
    change f _ _ = x * f y _ + y * f x _; simp only [V, q]; exact P.2 ..
   exact ⟨E.liftKaehlerDifferential.uncurryLeft, fun a => by
    change E.liftKaehlerDifferential (d _) (d ∘ Fin.tail a) = _
    rw [E.liftKaehlerDifferential_comp_D]; dsimp [E]; rw [V]
    exact qR P.1 (funext (Fin.cases rfl fun _ => rfl))⟩
 refine ⟨fun _ _ h => AlternatingMap.ext (DFunLike.congr_fun (U (vF (qR (·.1.1.1) h))) ·),
  fun P => let ⟨g, H⟩ := B P; ⟨⟨g, fun v p q _ N => R g ({p, q}ᶜ) v fun a => ?_⟩, by
   cases P; dsimp [altFormKaehlerToMultideriv]; congr 1; ext a; exact H a⟩⟩
 let u i := if i = p ∨ i = q then v i else d (a i)
 let l x := g.toLinearMap (update u p x) q; let r y := g.toLinearMap (update u q y) p
 have s x y : r y x = l x y := qR g (update_comm N.symm ..)
 have z x : l (d x) (d x) = 0 := (qR g (funext fun _ => by simp [u, update_apply]; grind)
  ).trans ((H _).trans (P.1.map_eq_zero_of_eq (update (update a p x) q x) (by simp [N]) N))
 have A x y : l (x + y) (x + y) = l x x + l y y + (l x + r x) y := by
  simp only [map_add, LinearMap.add_apply, ← s]; simp only [map_add, s]; ring
 have W x : l x + r x = 0 := L _ fun b => by
  simpa [s, add_comm] using DFunLike.congr_fun (L (l (d b) + r (d b)) fun c => by
   simpa [A, z] using z (b + c)) x
 exact (qR g (funext fun _ => by simp [u, update_apply]; grind) : _ = l (v q) (v q)).trans <|
  span_induction (p := fun x _ => l x x = 0) (by rintro _ ⟨_, rfl⟩; exact z _) (map_zero _)
  (fun _ _ _ _ a b => by simp [A, a, b, W]) (fun _ _ _ a => by
   simp only [map_smul, ← s]; simp [s, a]) ((span_range_derivation k F).symm ▸ Submodule.mem_top)
end
section
open MvPolynomial
variable {F J I₁ : Type u} [CommRing F]
noncomputable def cliffordActive [DecidableEq J] (c : I₁ → J →₀ F) (τ : I₁ →₀ ℕ) : Finset J :=
 τ.support.biUnion fun r => (c r).support
noncomputable def cliffordWeight [DecidableEq J] [DecidableEq I₁] (c : I₁ → J →₀ F) (B : Finset J)
 (τ : I₁ →₀ ℕ) : F := ((piFinset fun _ : B => τ.support).filter fun π =>
  ∀ r ∈ τ.support, #(univ.filter fun j : B => π j = r) = τ r).sum fun π => ∏ j : B, c (π j) j.1
private noncomputable def wU (c : I₁ -> J →₀ F) (R : Finset I₁) (B : Finset J) : vM I₁ F :=
 ∏ j ∈ B, ∑ r ∈ R, monomial (.single r 1) (c r j)
section
variable [DecidableEq J] [DecidableEq I₁]
private lemma cw (c : I₁ -> J →₀ F) (B : Finset J) {t : I₁ →₀ ℕ} {R} (u : t.support ⊆ R) :
 cliffordWeight c B t = (wU c R B).coeff t := by
 simp only [wU, ← prod_coe_sort B, prod_univ_sum (fun _ : B => R), vC, ← monomial_sum_prod,
  coeff_monomial, ← sum_filter, cliffordWeight]; congr 1; ext f
 simp only [qZ, mem_piFinset, Finsupp.ext_iff, Finsupp.finsetSum_apply, single_apply, sum_boole,
  Nat.cast_id, Finsupp.mem_support_iff]
 exact ⟨fun ⟨p, h⟩ => ⟨fun j => u (by simp [p j]), fun r => if m : t r = 0 then by
  simp only [m, card_eq_zero, filter_eq_empty_iff]; grind else h r m⟩,
  fun ⟨_, h⟩ => ⟨fun j => h (f j) ▸ card_ne_zero.mpr ⟨j, by simp⟩, fun r _ => h r⟩⟩
private lemma bZ {c : I₁ -> J →₀ F} {B : Finset J} {τ : I₁ →₀ ℕ}
 (h : cliffordWeight c B τ ≠ 0) : #B = τ.sum fun _ m => m := by
 obtain ⟨f, m, _⟩ := exists_ne_zero_of_sum_ne_zero h; rcases qZ.mp m with ⟨p, q⟩
 rw [Finsupp.sum, ← vN rfl q, ← card_biUnion fun _ _ _ _ _ => vQ.mpr (by grind),
  ← card_coe B]; exact qR card (ext fun j => by simpa using mem_piFinset.mp p j)
private lemma bn {c : I₁ -> J →₀ F} {B : Finset J} {τ : I₁ →₀ ℕ}
 (h : cliffordWeight c B τ ≠ 0) : B ⊆ cliffordActive c τ := fun j m =>
 let ⟨f, p, z⟩ := exists_ne_zero_of_sum_ne_zero h; mem_biUnion.mpr ⟨f ⟨j, m⟩,
  mem_piFinset.mp (qZ.mp p).1 _,
  Finsupp.mem_support_iff.mpr fun e => z (prod_eq_zero (mem_univ _) e)⟩
private lemma b6 (c : I₁ -> J →₀ F) (τ : I₁ →₀ ℕ) :
 cliffordWeight c ∅ τ = if τ = 0 then 1 else 0 := by
 simpa [cw c ∅ le_rfl, wU, eq_comm] using coeff_one τ (R := F)
private lemma c4 (c : I₁ -> J →₀ F) {B₁ B₂ : Finset J} (hdj : Disjoint B₁ B₂) (τ :
 I₁ →₀ ℕ) : (∑ τ₁ ∈ finsuppSubFinset τ, cliffordWeight c B₁ τ₁ * cliffordWeight c B₂ (τ - τ₁)) =
 cliffordWeight c (B₁ ∪ B₂) τ := by
 rw [cw c _ le_rfl, wU, prod_union hdj, vK, sb]; exact vN rfl fun _ h => by
  rw [cw c B₁ (support_mono (ms.mp h)), cw c B₂ (support_mono tsub_le_self)]; rfl
end
/-- Tm. -/
structure CliffordExtPolyTerm (F J I₁ : Type u) [CommRing F] (c : I₁ → J →₀ F) (n : ℕ) : Type u
 where
 /-- Vl. -/
 coeff : ExtPolyTerm F J I₁ n
private abbrev qT := CliffordExtPolyTerm
/-- Ml. -/
noncomputable def cliffordPolyMul (c : I₁ → J →₀ F) {a d : ℕ} (f : CliffordExtPolyTerm F J I₁ c a)
 (g : CliffordExtPolyTerm F J I₁ c d) : CliffordExtPolyTerm F J I₁ c (a + d) :=
 let j := Classical.decEq J; let u := (@instUnion J j).1; let s := (@instSDiff J j).1
 ⟨fun q => (finsuppSubFinset q.1.2).sum fun v => (finsuppSubFinset (q.1.2 - v)).sum fun w =>
  let t := q.1.2 - v - w; let U := u q.1.1 (@cliffordActive _ _ _ _ j c t)
  (U.powerset ×ˢ U.powerset).sum fun P => if u (s P.1 P.2) (s P.2 P.1) = q.1.1 then if h : #P.1 + 2
   * v.sum (fun _ m => m) = a ∧ #P.2 + 2 * w.sum (fun _ m => m) = d then @cliffordWeight _ _ _ _ j
   (Classical.decEq I₁) c ((@instInter J j).1 P.1 P.2) t * f.1 ⟨(P.1, v), h.1⟩ * g.1 ⟨(P.2, w), h.2⟩
   else 0 else 0⟩
private lemma bd [DecidableEq J] [DecidableEq I₁] (c : I₁ -> J →₀ F) {a d : ℕ}
 (f : CliffordExtPolyTerm F J I₁ c a) (g : CliffordExtPolyTerm F J I₁ c d)
 (q : ExtPolyIdx J I₁ (a + d)) :
 (cliffordPolyMul c f g).coeff q = ∑ v ∈ finsuppSubFinset q.1.2, ∑ w ∈ finsuppSubFinset (q.1.2 - v),
  let t := q.1.2 - v - w; let U := q.1.1 ∪ cliffordActive c t
  ∑ P ∈ U.powerset ×ˢ U.powerset, if P.1
  ∆ P.2 = q.1.1 then if h : #P.1 + 2 * v.sum (fun _ m => m) = a ∧ #P.2 + 2 * w.sum (fun _ m => m) =
  d then cliffordWeight c (P.1 ∩ P.2) t * f.coeff ⟨(P.1, v), h.1⟩ * g.coeff ⟨(P.2, w), h.2⟩
   else 0 else 0 := by
 unfold cliffordPolyMul; cases elim (Classical.decEq J) ‹_›; cases elim (Classical.decEq I₁) ‹_›
 rfl
section
variable [DecidableEq J] {c : I₁ → J →₀ F}
private lemma dp {A S U : Finset J} (a : A ∈ U.powerset) (s : S ⊆ U) : A ∆ S ∈ U.powerset :=
 qB.mpr (symmDiff_subset_union.trans (union_subset (qB.mp a) s))
private lemma al {u v : I₁ →₀ ℕ} (h : u ≤ v) : cliffordActive c u ⊆ cliffordActive c v :=
 biUnion_subset_biUnion_of_subset_left _ (support_mono h)
private lemma wn [vB I₁] {A S u t} (h : t ≤ u)
 (n : A ∉ (S ∪ cliffordActive c u).powerset) : cliffordWeight c (A \ S) t = 0 :=
 by_contra fun w => n <| qB.mpr <| by
  have := bn w; have := al (c := c) h; grind
private noncomputable def kU (c : I₁ -> J →₀ F) (R : Finset I₁) (U : Finset J)
 (X Y : Finset J -> vM I₁ F) (S) := ∑ A ∈ U.powerset, X A * (Y (A ∆ S) * wU c R (A \ S))
private lemma mU {R} {U S : Finset J} (h : S ⊆ U) (X Y : Finset J -> vM I₁ F) :
 kU c R U X Y S = kU c R U Y X S := sum_bij' (fun A _ => A ∆ S) (fun A _ => A ∆ S)
 (fun _ a => dp a h) (fun _ a => dp a h) (by simp) (by simp) fun A _ => by
  rw [symmDiff_symmDiff_cancel_right, show A ∆ S \ S = A \ S by ext; simp, mul_left_comm]
private lemma ce {a d} {u v : I₁ →₀ ℕ} (l : v ≤ u) {S U} (O : S ∪ cliffordActive c v ⊆ U)
 (f : qT F J I₁ c a) (g : qT F J I₁ c d) :
 pE (cliffordPolyMul c f g).1 S v = (kU c u.support U (eU u f.1) (eU u g.1) S).coeff v := by
 classical
 have s {p q} : v - p - q ≤ v := tsub_le_self.trans tsub_le_self; let V := S ∪ cliffordActive c v
 have r {p q} A := (cw c A (support_mono (s.trans l : v - p - q ≤ u))).symm
 trans ∑ p ∈ finsuppSubFinset v, ∑ q ∈ finsuppSubFinset (v - p), ∑ A ∈ V.powerset,
  pE f.1 A p * (pE g.1 (A ∆ S) q * cliffordWeight c (A \ S) (v - p - q)); swap
 · simp only [kU, vC, vK, sb, mul_sum]; rw [← sum_subset (powerset_mono.mpr O)
    fun _ _ n => by simp +contextual [r, wn s n], sum_comm]
   exact vN rfl fun _ m => (vN rfl fun _ n => vN rfl fun _ _ => by
    rw [eC ((ms.mp m).trans l), eC ((ms.mp n).trans (tsub_le_self.trans l)), r]).trans sum_comm
 dsimp [pE]; split_ifs
 · rw [bd]; refine vN rfl fun p _ => vN rfl fun q _ => ?_
   dsimp; rw [sum_product, vN rfl fun A m => vL (A ∆ S) (fun _ _ n => if_neg
    fun e => n (by rw [← e]; simp)) fun h => (h (dp m vU)).elim]
   refine (vN rfl fun A _ => ?_).trans (sum_subset (powerset_mono.mpr
    (union_subset_union_right (al s))) fun _ _ n => by simp [wn le_rfl n])
   simp only [symmDiff_symmDiff_cancel_left, ↓reduceIte, show A ∩ (A ∆ S) = A \ S by
    ext; simp [mem_symmDiff]; tauto]
   by_cases x : #A + 2 * dg p = a <;> by_cases y : #(A ∆ S) + 2 * dg q = d <;> simp [x, y]; ring
 · refine (vW fun p P => vW fun q Q => vW fun A _ => ?_).symm
   by_cases w : cliffordWeight c (A \ S) (v - p - q) = 0; · simp [w]
   have : #S + 2 * #(A \ S) = #A + #(A ∆ S) := by
    rw [← card_sdiff_add_card_inter S A, ← card_sdiff_add_card_inter A S, Finset.symmDiff_def,
     card_union_of_disjoint disjoint_sdiff_sdiff, inter_comm]; omega
   have := bZ w; have := fd (ms.mp P); have := fd (ms.mp Q)
   dsimp [dg] at *; split_ifs <;> [omega; simp; simp; simp]
end
variable (F J I₁) (c : I₁ → J →₀ F)
instance instAddCommGroupCliffordTerm (n : ℕ) : AddCommGroup (CliffordExtPolyTerm F J I₁ c n) :=
 Equiv.addCommGroup ⟨(·.1), .mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩
instance instModuleCliffordTerm (n : ℕ) : Module F (CliffordExtPolyTerm F J I₁ c n) :=
 AddEquiv.module F (⟨⟨(·.1), .mk, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩ : CliffordExtPolyTerm F J I₁ c n ≃+ ExtPolyTerm F J I₁ n)
variable {F J I₁} in
lemma cpx : GAl (CliffordExtPolyTerm F J I₁ c) (fun a => ⟨fun _ => a⟩) (cliffordPolyMul c) ∧ ∀ x y :
 GradedMonoid (CliffordExtPolyTerm F J I₁ c), wB _ (cliffordPolyMul c x.2 y.2) = wB _
 (cliffordPolyMul c y.2 x.2) := by
 classical
 let T := qT F J I₁ c; let M {a b} := cliffordPolyMul c (a := a) (d := b)
 have k {a b x y} h e := gE (A := T) (pE ·.1) (qR CliffordExtPolyTerm.mk <| pI ·)
  (a := a) (b := b) h (x := x) (y := y) (funext₂ e)
 have O {a b} (x : T a) (y : T b) S u : pE (M x y).1 S u = pE (M y x).1 S u := by
  simp only [M, ce le_rfl subset_rfl, mU vU]
 have C (x y : GradedMonoid T) := k (add_comm ..) (O x.2 y.2)
 have L r (x : GradedMonoid T) : wB _ (M (a := 0) ⟨fun _ => r⟩ x.2) = wB x.1 (r • x.2) :=
  k (zero_add _) fun S u => by
   rw [ce le_rfl subset_rfl, kU, vL ∅ (by simp +contextual [e0]) (by simp), e0, if_pos rfl,
    show ∅ ∆ S = S from bot_symmDiff S, wU, empty_sdiff, prod_empty, mul_one, coeff_C_mul]
   exact cr r x.2.1 S u
 have P {a b} (x : T a) (y z : T b) : M x (y + z) = M x y + M x z := qR _ <| funext fun _ => by
   change (M x (y + z)).1 _ = (M x y).1 _ + (M x z).1 _; dsimp [M, cliffordPolyMul]
   simp only [← vD]; congr! 3; split_ifs <;> [exact mul_add ..; simp; simp]
 have Q {n} (a b : T n) S u : pE (a + b).1 S u = pE a.1 S u + pE b.1 S u := by
  dsimp [pE]; split_ifs <;> [rfl; exact (zero_add 0).symm]
 refine ⟨⟨P, fun x y z => qR _ <| pI <| funext₂ fun S u => by
   change pE (M (x + y) z).1 S u = pE (M x z + M y z).1 S u
   simpa only [O _ z, Q] using qR (pE ·.1 S u) (P z x y), L,
  fun r x => (C x ⟨0, _⟩).trans (L r x), fun x y z => k (add_assoc ..) fun S u => ?_⟩, C⟩
 let U := S ∪ cliffordActive c u; let R := u.support
 have H {p q r} (f : T p) (g : T q) (h : T r) : pE (M (M f g) h).1 S u =
  (kU c R U (kU c R U (eU u f.1) (eU u g.1)) (eU u h.1) S).coeff u := (ce le_rfl subset_rfl
  ..).trans <| by
   simp only [kU, vC]; exact vN rfl fun _ m => eK (fun _ l =>
    (eC l ..).trans (ce l (union_subset (qB.mp m) ((al l).trans qO)) ..)) fun _ _ => rfl
 rw [H]; conv_rhs => rw [O x.2, H, mU vU]
 simp only [kU, sum_mul, mul_sum]; rw [sum_comm]; refine qR (fun p : vM I₁ F => p.coeff u) <| vN rfl fun B m => ?_
 have d A (h : A ∈ U.powerset) := dp m (qB.mp h)
 refine sum_bij' (fun A _ => B ∆ A) (fun A _ => B ∆ A) d d (by simp) (by simp) fun A _ => ?_
 rw [show B ∆ A ∆ (B ∆ S) = A ∆ S by ext; simp [mem_symmDiff]; tauto]
 suffices wU c R (B \ A) * wU c R (A \ S) = wU c R (B ∆ A \ (B ∆ S)) * wU c R (B \ S) by
  convert qR (eU u x.2.1 B * eU u y.2.1 (B ∆ A) * eU u z.2.1 (A ∆ S) * ·) this using 1 <;> ring
 simp only [wU]; rw [← prod_union (vQ.mpr (by grind)),
  ← prod_union (vQ.mpr (by simp [mem_symmDiff]; tauto))]
 congr 1; ext; simp [mem_symmDiff]; tauto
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
/-- Sr. -/
abbrev CliffordExtPolySeries : Type u := ⨁ n : ℕ, CliffordExtPolyTerm F J I₁ c n
/-- Gn. -/
noncomputable def cliffordExtGen (j : J) : CliffordExtPolySeries F J I₁ c := of (CliffordExtPolyTerm
 F J I₁ c) 1 ⟨fun q => @ite F (q.1.1 = {j} ∧ q.1.2 = 0) (Classical.propDecidable _) 1 0⟩
/-- Sq. -/
theorem cliffordExtGen_sq (j : J) : (∀ r : I₁, (((cliffordExtGen F J I₁ c j) ^ 2) 2).coeff ⟨(∅,
 Finsupp.single r 1), congrArg (0 + 2 * ·) (Finsupp.sum_single_index rfl)⟩ = c r j) ∧ ((∀ j' : J,
 (cliffordExtGen F J I₁ c j') ^ 2 = 0) ↔ c = 0) := by
 classical
 let G := cliffordExtGen F J I₁; have g (c : _ → _ →₀ F) k : G c k ^ 2 = of _ 2 ⟨fun q =>
  if q.1.1 = ∅ then cliffordWeight c {k} q.1.2 else 0⟩ := by
  rw [show G c k = of _ 1 ⟨fun q => if q.1.1 = {k} ∧ q.1.2 = 0 then 1 else 0⟩ by
   unfold G cliffordExtGen; convert rfl, sq, vO]; refine qR _ (qR _ (funext
   fun q => ?_)); change (cliffordPolyMul c _ _).1 q = _; rw [bd,
   vL 0 (by simp +contextual) (by simp [ms]), vL 0 (by simp +contextual)
   (by simp [ms])]; dsimp; rw [tsub_zero, tsub_zero, vL ({k}, {k}) (fun ⟨A, B⟩ _ _ =>
   by by_cases A = {k} <;> by_cases B = {k} <;> simp_all) fun h => by
    by_cases w : cliffordWeight c {k} q.1.2 = 0; · simp [w]
    exact (h (by simp [bn w (mem_singleton_self k)])).elim]
  by_cases h : q.1.1 = ∅ <;> simp [h, eq_comm]
 have e k r : ((G c k ^ 2) 2).1 ⟨(∅, .single r 1), by simp⟩ = c r k := by
  simp [g, cw c {k} Finsupp.support_single_subset, wU, coeff_monomial]
 exact ⟨e j, fun h => by ext r k; exact (e k r).symm.trans (by rw [h]; rfl),
  fun h k => by rw [h, g, ← map_zero (of _ 2)]; congr 2; ext; simp [cliffordWeight]⟩
end
section
variable (F J I₁ : Type u) [CommRing F] [CharP F 2] [LinearOrder J]
variable {F J I₁} in
lemma czm {a d} (f : CliffordExtPolyTerm F J I₁ 0 a) (g : CliffordExtPolyTerm F J I₁ 0 d) :
 (cliffordPolyMul 0 f g).coeff = extPolyMul f.coeff g.coeff := pI <| funext₂ fun S u => by
 classical rw [ce (u := u) (U := S) le_rfl (union_subset subset_rfl (by simp [cliffordActive])),
  pe (u := u) le_rfl, kU, eM]; congr! 3 with _ m; have s := qB.mp m
 simp [wU, sdiff_eq_empty_iff_subset.mpr s, symmDiff_of_le s, zsmul_eq_mul, CharTwo.neg_eq]
/-- Eq. -/
noncomputable def cliffordExtPolyEquivOfZero : CliffordExtPolySeries F J I₁ (0 : I₁ → J →₀ F) ≃ₐ[F]
 CompletedExtPolySeries F J I₁ := dE (fun _ => ⟨⟨⟨CliffordExtPolyTerm.coeff, fun _ _ => rfl⟩, fun _
 _ => rfl⟩, .mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩) czm fun _ => lo _ _
/-- Eq. -/
noncomputable def cliffordExtPolyEquivExtSeriesOfIsEmpty (c : I₁ → J →₀ F) [hI : IsEmpty I₁] :
 CliffordExtPolySeries F J I₁ c ≃ₐ[F] CompletedExteriorSeries F J := (show _ ≃ₐ[F]
 CliffordExtPolySeries F J I₁ 0 from (funext hI.elim : c = 0) ▸ .refl).trans
 ((cliffordExtPolyEquivOfZero F J I₁).trans (extPolyEquivExtSeriesOfIsEmpty F J I₁))
end
end
/-- Equivalence of `AltMultiderivation k F n` with its defining Leibniz submodule. -/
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
/-- Pointwise additive commutative group structure on `AltMultiderivation k F n`. -/
noncomputable instance instAddCommGroupAltMultiderivation (k F : Type u) [Field k] [CommRing F]
  [Algebra k F] (n : ℕ) : AddCommGroup (AltMultiderivation k F n) :=
 Equiv.addCommGroup (altMultiderivEquiv k F n)
/-- Pointwise `F`-module structure on `AltMultiderivation k F n`. -/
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
private abbrev kc := @CharTwo.add_self_eq_zero
private abbrev h7 := @Classical.choose_spec
private abbrev j1 := @Submodule.Quotient.mk
private abbrev kZ := @linearCombination_apply
private abbrev jV := @aa
private abbrev en := @Subtype.ext
private abbrev ia := @MultilinearMap.ext
private abbrev gD := @Finsupp.ext
private abbrev lq := @IsScalarTower.algebraMap_apply
private abbrev jp := @aj
private abbrev jb := @sum_add_distrib
private lemma jg {P : Prop} (h : ¬ P -> False) : P := Classical.byContradiction h
private lemma gz {I R M} [Semiring R] [AddCommMonoid M] [Module R M] (B : Basis I R M)
  (x : M) : (B.repr x).sum (fun i c => c • B i) = x := B.linearCombination_repr x
private lemma fC {X R N} [Semiring R] [AddCommMonoid N] [Module R N]
  {f g : (X →₀ R) →ₗ[R] N} (h : ∀ a, f (.single a 1) = g (.single a 1)) (z) : f z = g z :=
 congr($(lhom_ext' fun a => ext_ring (h a)) z)
private abbrev gM {R M α} [Ring R] [AddCommGroup M] [Module R M] {v : α -> M} :=
 (linearIndependent_iff' (R := R) (v := v)).mpr
private lemma ku {R M X Y} [Ring R] [AddCommGroup M] [Module R M] {v : X -> M}
    {w : Y -> M} (hw : LinearIndependent R w) {S : Finset X} {r : X -> Y} (hi : Set.InjOn r S)
    (hv : ∀ a ∈ S, w (r a) = v a) {c : X -> R} (hc : ∑ a ∈ S, c a • v a = 0) {i} (h : i ∈ S) :
    c i = 0 := linearIndependent_iff.mp (hw.comp (r ·.1) fun a b e => en
  (hi a.2 b.2 e)) (c ·.1) (by rw [← sum_attach S] at hc; simpa [hv] using hc) ⟨i, h⟩
private def iC {S K} [CommSemiring S] [CommRing K] [Algebra S K] (d : K -> K)
  (ha : ∀ x y, d (x + y) = d x + d y) (hm : ∀ x y, d (x * y) = x * d y + y * d x)
  (hs : ∀ s, d (algebraMap S K s) = 0) : Derivation S K K :=
 .mk' ⟨⟨d, ha⟩, fun _ _ => by simp [smul_def, hm, hs]⟩ fun _ _ => by simp [hm]
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
/-- Mac Lane separability. -/
def IsMacLaneSeparable : Prop := ∀ (p : ℕ), p.Prime → ∀ [CharP k p] {n : ℕ} (a : Fin n → k) (y : Fin
  n → F), (∀ x : Fin n → k, (∑ i, x i ^ p * a i) = 0 → ∀ i, x i = 0) → (∑ i, y i ^ p * algebraMap
  k F (a i)) = 0 → ∀ i, y i = 0
/-- Char-zero separability. -/
lemma isMacLaneSeparable_of_charZero [CharZero k] : IsMacLaneSeparable k F :=
 fun _ h c => (h.ne_zero (CharP.eq k c (.ofCharZero k))).elim
/-- Perfect separability. -/
lemma isMacLaneSeparable_of_perfectField [PerfectField k] : IsMacLaneSeparable k F :=
  fun p hp _ n a y h s i => by
    let _ := Fact.mk hp
    have hl : LinearIndependent k a := linearIndependent_iff.mpr fun c hc => by
      simpa using h ((frobeniusEquiv k p).symm ∘ c) (by simpa [frobeniusEquiv_symm_pow_p] using hc)
    have := (Fintype.card_le_one_iff_subsingleton (α := Fin n)).mp
      (by simpa using hl.fintype_card_le_finrank)
    exact eq_zero_of_pow_eq_zero (by simpa [Fintype.sum_subsingleton _ i, hl.ne_zero i] using s)
end
/-- `GenRatFunc` separability. -/
theorem isMacLaneSeparable_genRatFunc (k I : Type u) [Field k] :
    IsMacLaneSeparable k (GenRatFunc k I) := fun p hp _ _ a y h s i => by
  classical
  open MvPolynomial in
  let _ := Fact.mk hp; let M := MvPolynomial I k; let K := GenRatFunc k I
  let g := algebraMap M K; have _ := charP_of_injective_algebraMap (C_injective I k) p
  have inj := injective M K
  obtain ⟨d, hd⟩ := exist_integer_multiples_of_finset (nonZeroDivisors M) (univ.image y)
  choose P hP using fun j => hd _ (mem_image_of_mem _ (mem_univ j))
  have cp (R : MvPolynomial I k) m : (R ^ p).coeff (p • m) = R.coeff m ^ p := induction_on' R
    (fun _ _ => by simp only [monomial_pow, coeff_monomial, Finsupp.ext_iff, Finsupp.smul_apply,
      smul_eq_mul, mul_eq_mul_left_iff, or_iff_left hp.ne_zero]; split_ifs <;> simp [hp.ne_zero])
    fun _ _ u v => by simp [add_pow_char, u, v]
  have h0 : ∑ j, C (a j) * P j ^ p = 0 := (map_eq_zero_iff g inj).mp <| by
    rw [map_sum, sum_congr rfl fun j _ => show g _ = g d.1 ^ p * (y j ^ p * algebraMap k _ (a j)) by
      rw [map_mul, map_pow, show g (P j) = g d.1 * y j by simpa [smul_def] using hP j]
      change algebraMap k _ _ * _ = _; ring, ← mul_sum, s, mul_zero]
  have z : P i = 0 := MvPolynomial.ext _ _ fun m => h (fun j => (P j).coeff m)
    (by simp only [← cp, mul_comm _ (a _), ← coeff_C_mul, ← coeff_sum, h0]; rfl) i
  simpa [z, smul_def, (map_ne_zero_iff g inj).mpr (nonZeroDivisors.ne_zero d.2)] using hP i
/-- `InfRatFunc` separability. -/
theorem isMacLaneSeparable_infRatFunc (k : Type u) [Field k] :
  IsMacLaneSeparable k (InfRatFunc k) := isMacLaneSeparable_genRatFunc k (ULift.{u} ℕ)
section
open TrivSqZeroExt
variable {k A K : Type u} [CommRing k] [CommRing A] [IsDomain A] [Field K] [Algebra k A]
  [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
lemma exF (d : Derivation k A K) : ∃ e : Derivation k K K, ∀ a, e (algebraMap A K a) = d a := by
  let g := algebraMap A K
  let p : A →+* TrivSqZeroExt K K := ⟨⟨⟨fun a => inl (g a) + inr (d a), by ext <;> simp⟩,
    fun _ _ => by ext <;> simp [d.leibniz, smul_def]; ring⟩,
    by ext <;> simp, fun _ _ => by ext <;> simp⟩
  let q : K →+* _ := lift (g := p) fun s => isUnit_iff_isUnit_fst.mpr <| Ne.isUnit
    (by simpa [p] using (map_ne_zero_iff g (injective A K)).mpr (nonZeroDivisors.ne_zero s.2))
  have hq a : q (g a) = p a := lift_eq (g := p) _ a
  have hf x : (q x).fst = x := RingHom.congr_fun (ringHom_ext (nonZeroDivisors A) (RingHom.ext
    fun a => (congrArg fst (hq a)).trans (add_zero _)) : (fstHom K K K).toRingHom.comp q = .id K) x
  have h a : (q (g a)).snd = d a := (congrArg snd (hq a)).trans (zero_add _)
  exact ⟨iC (fun x => (q x).snd) (by simp) (fun _ _ => by simp [hf]; ring) fun _ => by
    rw [lq k A K, h]; simp, h⟩
/-- Fraction derivation. -/
noncomputable def fractionRingDeriv (D : Derivation k A K) : Derivation k K K :=
 Classical.choose (exF D)
private lemma bm (D : Derivation k A K) :
  ∀ a, fractionRingDeriv D (algebraMap A K a) = D a := h7 (exF D)
end
lemma grK (k I : Type u) [Field k] :
  let v (i : I) := D k (GenRatFunc k I) (algebraMap (MvPolynomial I k) _ (.X i))
  LinearIndependent (GenRatFunc k I) v ∧ ⊤ ≤ span (GenRatFunc k I) (.range v) := by
 classical open MvPolynomial in
 intro v; let K := GenRatFunc k I; let g := algebraMap (MvPolynomial I k) K
 let M := span K (.range v)
 have hp P : D k K (g P) ∈ M := induction_on (motive := fun P => D k K (g P) ∈ M) P
  (fun _ => by rw [← algebraMap_eq, ← lq k _ K]; simp)
  (fun _ _ a b => by simpa using add_mem a b) fun _ j a => by
   simpa [leibniz] using add_mem (M.smul_mem _ (subset_span ⟨j, rfl⟩)) (M.smul_mem _ a)
 refine ⟨gM fun _ _ hc i h => by
  simpa [v, K, g, bm, pderiv_X, Pi.single_apply, apply_ite g, h] using
   congrArg (fractionRingDeriv ((Algebra.linearMap _ K).compDer (pderiv
    i))).liftKaehlerDifferential hc, ?_⟩
 rw [← span_range_derivation, span_le]; rintro _ ⟨z, rfl⟩
 obtain ⟨⟨a, s⟩, hs⟩ := surj (nonZeroDivisors (MvPolynomial I k)) z
 exact inv_smul_smul₀ ((map_ne_zero_iff g (injective _ K)).mpr (nonZeroDivisors.ne_zero s.2)) (D k
  K z) ▸ smul_mem M _
  (eq_sub_of_add_eq' ((leibniz (D k K) z _).symm.trans (congrArg _ hs)) ▸ sub_mem
  (hp a) (smul_mem M _ (hp s.1)))
/-- `GenRatFunc` Kaehler basis. -/
noncomputable def genRatFuncKaehlerBasis (k I : Type u) [Field k] :
  Basis I (GenRatFunc k I) Ω[GenRatFunc k I⁄k] := .mk (grK k I).1 (grK k I).2
/-- `p`-th power subfield. -/
def pthPowerSubfield (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Subfield K :=
 (frobenius K p).fieldRange
/-- Bounded `p`-exponent. -/
def IsPExp (p : ℕ) {I : Type u} (α : I →₀ ℕ) : Prop := ∀ i, α i < p
private abbrev ff (p : ℕ) (I : Type u) := {α : I →₀ ℕ // IsPExp p α}
private abbrev d7 (K : Type u) [Field K] (p) [Fact p.Prime] [CharP K p] :=
 pthPowerSubfield K p
section
variable {K I J : Type u} [CommMonoidWithZero K]
/-- Monomial `pMonom v a`. -/
noncomputable def pMonom (v : I → K) (α : I →₀ ℕ) : K := α.prod (v · ^ ·)
private lemma a9 (v : I -> K) : pMonom v 0 = 1 := prod_zero_index
private lemma bz (v : I -> K) (α β) : pMonom v (α + β) = pMonom v α * pMonom v β :=
  prod_add_index' (by simp) fun _ _ _ => pow_add ..
private lemma aK (v : I -> K) (i e) : pMonom v (.single i e) = v i ^ e :=
 prod_single_index (pow_zero _)
private lemma iK (v : J -> K) (f : I -> J) (a : I →₀ ℕ) :
    pMonom v (a.mapDomain f) = a.prod (fun i e => v (f i) ^ e) :=
  prod_mapDomain_index (by simp) fun _ _ _ => pow_add ..
private noncomputable def ka {p} {s t : Set K} (h : s ⊆ t) (a : ff p t) : ff p s :=
 ⟨comapDomain _ a.1 (Set.inclusion_injective h).injOn, fun _ => a.2 _⟩
private lemma lc {p} {s t : Set K} (h : s ⊆ t) (a : ff p t)
  (ha : ∀ y ∈ a.1.support, y.1 ∈ s) : (ka h a).1.mapDomain (Set.inclusion h) = a.1 ∧
   pMonom (·.1) (ka h a).1 = pMonom (·.1) a.1 :=
 have e := mapDomain_comapDomain _ (Set.inclusion_injective h) a.1 fun y m => ⟨⟨y.1, ha y m⟩, rfl⟩
 ⟨e, (iK (·.1 : t -> K) (Set.inclusion h) _).symm.trans (congrArg _ e)⟩
end
private noncomputable def d5 (p : ℕ) {I} := mapRange (α := I) (· % p) (Nat.zero_mod p)
private noncomputable def dy (p : ℕ) {I} := mapRange (α := I) (· / p) (Nat.zero_div p)
private lemma bV {p} (h : 0 < p) {I} (a : I →₀ ℕ) : IsPExp p (d5 p a) :=
 fun _ => Nat.mod_lt _ h
private noncomputable def kQ {p} {I J : Type u} (e : I ≃ J) : ff p I ≃ ff p J :=
  let f {A B} (g : A ≃ B) (a : ff p A) : ff p B := ⟨a.1.mapDomain g, fun j => by
    simpa [mapDomain_apply_of_injective g.injective] using g.apply_symm_apply j ▸ a.2 (g.symm j)⟩
  ⟨f e, f e.symm, fun _ => en (by simp [f, ← mapDomain_comp]),
    fun _ => en (by simp [f, ← mapDomain_comp])⟩
private lemma bg {K I : Type u} [CommRing K] (p) (v : I -> K) (a : I →₀ ℕ) :
    pMonom v a = pMonom v (dy p a) ^ p * pMonom v (d5 p a) := by
  conv_lhs => rw [show a = p • dy p a + d5 p a from gD fun _ =>
    (Nat.div_add_mod ..).symm, bz]
  refine congrArg (· * _) ?_; rw [pMonom, prod_of_support_subset _ support_smul _
    (by simp)]; simp [pMonom, Finsupp.prod, ← prod_pow, mul_comm p, pow_mul]
section
variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
/-- `p`-independence. -/
def IsPIndep (s : Set K) : Prop :=
 LinearIndependent (pthPowerSubfield K p) fun a : {a : s →₀ ℕ // IsPExp p a} => pMonom (·.1) a.1
/-- `p`-basis of `K`. -/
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
private lemma j2 {R K M I} [CommSemiring R] [CommRing K] [Algebra R K]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower R K M] (d : Derivation R K M)
    (N : Submodule K M) {v : I -> K} (hv : ∀ i, d (v i) ∈ N) (a : I →₀ ℕ) : d (pMonom v a) ∈ N := by
  classical
  exact induction_linear a (by simp [a9]) (fun _ _ a b => by
    simpa [bz, d.leibniz] using add_mem (N.smul_mem _ b) (N.smul_mem _ a)) fun i n => by
      rw [aK, d.leibniz_pow]; exact nsmul_mem (N.smul_mem _ (hv i)) n
private lemma ip {R K M} [CommSemiring R] [CommRing K] [Algebra R K] [AddCommGroup M]
  [Module K M] [Module R M] [IsScalarTower R K M] (p) [CharP K p] (d : Derivation R K M) (x) :
  d (x ^ p) = 0 := by simp [d.leibniz_pow, ← Nat.cast_smul_eq_nsmul K p]
section
variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
noncomputable def pthRoot (c : pthPowerSubfield K p) : K := Classical.choose c.2
private lemma aB (c : d7 K p) : pthRoot c ^ p = c.1 := h7 c.2
lemma rt0 : pthRoot (0 : pthPowerSubfield K p) = 0 := eq_zero_of_pow_eq_zero (aB 0)
private lemma di (c d : d7 K p) : pthRoot (c + d) = pthRoot c + pthRoot d :=
  frobenius_inj K p (by simp only [frobenius_def, add_pow_char, aB]; rfl)
private lemma ls {X} (f : X -> K) {c : Set (Set X)}
  (hc : ∀ s ∈ c, IsPIndep K p (f '' s)) (ch : IsChain (· ⊆ ·) c) (ne : c.Nonempty) :
  IsPIndep K p (f '' ⋃₀ c) := gM fun S g hg i hi => by
 classical
 obtain ⟨s, hs, hu⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion (f := (f '' ·))
  (s := S.biUnion (·.1.support.image Subtype.val)) ne (fun _ u _ v =>
   let ⟨t, h, x, y⟩ := ch.directedOn _ u _ v; ⟨t, h, Set.image_mono x, Set.image_mono y⟩)
  fun _ m => let ⟨_, _, m⟩ := mem_biUnion.mp m
   let ⟨⟨_, z, ⟨t, ht, h⟩, e⟩, _, q⟩ := mem_image.mp m; q ▸ Set.mem_iUnion₂.mpr ⟨t, ht, z, h, e⟩
 have hr {a} (m : a ∈ S) := lc (Set.image_mono (Set.subset_sUnion_of_mem hs)) a fun _ y =>
  hu (mem_biUnion.mpr ⟨a, m, mem_image_of_mem _ y⟩)
 exact ku (hc s hs) (fun _ u _ v e => en <| by rw [← (hr u).1, ← (hr v).1, e])
  (fun _ u => (hr u).2) hg hi
private lemma kO {I} (i : I) : IsPExp p (.single i 1) := fun j => by
 classical by_cases h : j = i <;> simp [h, hp.1.one_lt, hp.1.pos]
private lemma bP {s : Set K} (hs : IsPIndep K p s) {x}
    (hx : x ∉ pSpanSubmodule K p s) : IsPIndep K p (insert x s) := gM fun S c hc a hA => by
  classical
  open IntermediateField Polynomial in
  let Kp := d7 K p; let L := adjoin Kp s; let x0 : ↑(insert x s) := ⟨x, .inl rfl⟩
  have ha y : IsIntegral Kp y := ⟨X ^ p - C ⟨y ^ p, y, rfl⟩, monic_X_pow_sub_C _ hp.1.ne_zero,
    by rw [eval₂_sub, eval₂_X_pow, eval₂_C]; exact sub_self _⟩
  let pb := adjoin.powerBasis ((ha x).tower_top (A := L))
  have hd : pb.dim = p := by
    rw [adjoin.powerBasis_dim, ← minpoly.eq_of_irreducible_of_monic
      (X_pow_sub_C_irreducible_of_prime hp.1 (a := (⟨x ^ p, L.algebraMap_mem ⟨_, x, rfl⟩⟩ : L)) fun
      b hb => hx <| frobenius_inj K p (congrArg (·.1) hb) ▸ span_le.mpr (fun y m => by
          obtain ⟨g, rfl⟩ : ∃ g : s →₀ ℕ, y = pMonom (·.1) g := Submonoid.closure_induction
            (fun z h => ⟨.single ⟨z, h⟩ 1, by simp [aK]⟩) ⟨0, (a9 _).symm⟩
            (fun _ _ _ _ ⟨g, u⟩ ⟨d, v⟩ => ⟨g + d, by rw [bz, u, v]⟩) m
          exact bg p Subtype.val g ▸ smul_mem _ (⟨_, _, rfl⟩ : Kp)
            (subset_span ⟨⟨_, bV hp.1.pos g⟩, rfl⟩)) (by
          rw [← Algebra.adjoin_eq_span, ← adjoin_toSubalgebra_of_isAlgebraic
            fun y _ => (ha y).isAlgebraic]; exact b.2))
      (by simp [aeval_def, eval₂_X_pow]) (monic_X_pow_sub_C _ hp.1.ne_zero), natDegree_X_pow_sub_C]
  let eb (w : ff p ↑(insert x s)) : ff p _ :=
    ⟨w.1.erase x0, fun y => by by_cases e : y = x0 <;> simp [e, hp.1.pos, w.2 y]⟩
  have hr w := lc (Set.subset_insert x s) (eb w) fun y m =>
    y.2.resolve_left fun e => by simp [show y = x0 from en e, eb] at m
  dsimp only [eb] at hr
  let fk (w : ff p _) : Fin pb.dim := ⟨w.1 x0, (w.2 x0).trans_eq hd.symm⟩
  refine ku hs (S := S.filter (fk · = fk a)) (r := (ka _ <| eb ·))
    (fun u hu v hv e => en <| by
      rw [← single_add_erase x0 u.1, ← single_add_erase x0 v.1, show u.1 x0 = v.1 x0 from
        congrArg (·.1) ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm),
        ← (hr u).1, ← (hr v).1]
      exact congrArg (fun q : ff p s => _ + q.1.mapDomain _) e) (fun _ _ => rfl)
    (congrArg (·.1) <| linearIndependent_iff.mp pb.basis.linearIndependent
      (fun k => let A := L.toSubalgebra; ⟨∑ w ∈ S with fk w = k, c w • pMonom (·.1)
        (ka _ (eb w)).1, A.sum_mem fun _ _ => A.toSubmodule.smul_mem _ <|
          A.prod_mem fun y _ => A.pow_mem (subset_adjoin Kp s y.2) _⟩)
      (en <| by
        rw [AddSubmonoidClass.coe_finsetSum]; change _ = (0 : K)
        rw [← hc, ← sum_fiberwise_of_maps_to (g := fk) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun k _ => ?_; rw [pb.basis_eq_pow]; change _ * (pb.gen : K) ^ k.1 = _
        rw [show (pb.gen : K) = x by simp [pb, adjoin.powerBasis_gen], sum_mul]
        exact sum_congr rfl fun w h => by
          rw [← congrArg (·.1) (mem_filter.mp h).2, (hr w).2]
          conv_rhs => rw [← single_add_erase x0 w.1, bz, aK]
          change (c w).1 * _ * _ = (c w).1 * _; ring) (fk a)) (mem_filter.mpr ⟨hA, rfl⟩)
private lemma aR {s : Set K} (hs : IsPIndep K p s) :
  ∃ t : Set K, s ⊆ t ∧ IsPIndep K p t ∧ pSpanSubmodule K p t = ⊤ :=
 let ⟨t, h, m⟩ := zorn_subset_nonempty {t | IsPIndep K p t} (fun _ hc ch ne =>
  ⟨_, by simpa using ls id (fun _ h => by simpa using hc h) ch ne,
   fun _ => Set.subset_sUnion_of_mem⟩) s hs
 ⟨t, h, m.prop, eq_top_iff.mpr fun x _ => jg fun hx => hx <| subset_span ⟨⟨.single ⟨x,
  m.eq_of_subset (bP m.prop hx) (Set.subset_insert x t) ▸ .inl rfl⟩ 1, kO _⟩,
  by simp [aK]⟩⟩
private noncomputable def b9 {t : Set K} (hi : IsPIndep K p t) (sp : pSpanSubmodule K p t =
  ⊤) : PBasis K p t := ⟨Subtype.val, .mk hi sp.ge, fun _ => mk_apply hi _ _⟩
private lemma lO (R) {I : Type u} [CommRing R] [Algebra R K] (B : PBasis K p I)
  (N : Submodule K Ω[K⁄R]) (hB : ∀ i, D R K (B.val i) ∈ N) : ⊤ ≤ N := by
 rw [← span_range_derivation, span_le]; rintro _ ⟨x, rfl⟩; rw [← gz B.basis x, Finsupp.sum,
  map_sum]; exact N.sum_mem fun α _ => show D R K ((_ : d7 K p).1 * _) ∈ N by
   simpa [← aB, leibniz, ip p, B.basis_apply] using smul_mem N _ (j2 _ N hB α.1)
private lemma k8 {I R : Type u} [CommRing R] (B : PBasis K p I) (fst : R →+* K) (f : d7 K p →+* R)
    (z : I -> R) (hf : ∀ c, fst (f c) = c.1) (h0 : ∀ i, fst (z i) = B.val i) (hz : ∀ i, z i ^ p = f
    ⟨B.val i ^ p, _, rfl⟩) : ∃ Ψ : K →+* R, (∀ x, fst (Ψ x) = x) ∧ ∀ i, Ψ (B.val i) = z i := by
  classical
  let G : K →+ R := .mk' (fun x => (B.basis.repr x).sum fun a c => f c * pMonom z a.1) fun _ _ =>
    by rw [map_add, sum_add_index' (by simp) fun _ _ _ => by rw [map_add, add_mul]]
  have hs (c : d7 K p) a : G (c.1 * pMonom B.val a) = f c * pMonom z a := by
    let v := dy p a; let d : d7 K p := pMonom (fun i => ⟨B.val i ^ p, _, rfl⟩) v
    rw [bg p, show pMonom B.val v ^ p = d.1 by
        simp [d, pMonom, Finsupp.prod, ← prod_pow, ← pow_mul, mul_comm p],
      ← B.basis_apply ⟨_, bV hp.1.pos a⟩, show c.1 * (d.1 * _) = (c * d) • _ from
        (mul_assoc ..).symm]
    simp [G, bg p z a, mul_assoc, show f d = pMonom z v ^ p by
      simp [d, pMonom, Finsupp.prod, ← hz, ← prod_pow, pow_right_comm _ p]]; rfl
  refine ⟨⟨⟨⟨G, by simpa [a9] using hs 1 0⟩, fun x y => ?_⟩, map_zero G, map_add G⟩,
    fun x => by
      conv_rhs => rw [← gz B.basis x]
      simp [G, Finsupp.sum, hf, B.basis_apply, pMonom, Finsupp.prod, h0]; rfl,
    fun i => by simpa [aK] using hs 1 (.single i 1)⟩
  conv_lhs => rw [← gz B.basis x, ← gz B.basis y]
  simp only [Finsupp.sum, sum_mul_sum, map_sum, B.basis_apply]
  simp only [G, AddMonoidHom.mk'_apply, Finsupp.sum, sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => by
    change G ((_ : d7 K p).1 * _ * ((_ : d7 K p).1 * _)) = _
    rw [mul_mul_mul_comm, ← bz, ← Subsemiring.coe_mul, hs, map_mul, bz]; ring
lemma pBK {I : Type u} [Algebra (ZMod p) K] (B : PBasis K p I) : LinearIndependent K (D (ZMod p) K
    <| B.val ·) ∧ ⊤ ≤ span K (.range (D (ZMod p) K <| B.val ·)) := by
  classical
  open TrivSqZeroExt in
  refine ⟨gM fun _ _ hc i hi => ?_, lO (ZMod p) B _ fun i => subset_span ⟨i, rfl⟩⟩
  have _ := charP_of_injective_ringHom (f := inlHom K K) (fun _ _ => congrArg fst) p
  obtain ⟨Q, ha, hv⟩ := k8 B (fstHom K K K).toRingHom ((inlHom K K).comp (d7 K p).subtype)
    (fun j => inl (B.val j) + inr (if j = i then 1 else 0)) (fun _ => rfl) (by simp) fun _ => by
      obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hp.1.two_le
      rw [add_pow_char]; simp [pow_add, sq, inr_mul_inr, inl_pow]
  let d := iC (S := ZMod p) (fun x => (Q x).snd) (by simp)
    (fun _ _ => by simp [show ∀ x, (Q x).fst = x from ha]; ring)
    fun r => let ⟨_, e⟩ := ZMod.intCast_surjective r; by simp [← e]
  simpa [show ∀ j, d (B.val j) = _ from fun j => by simpa [d, iC] using congrArg snd (hv j), hi]
    using congrArg d.liftKaehlerDifferential hc
end
private noncomputable def b4 {K I J : Type u} [Field K] {p} [Fact p.Prime]
  [CharP K p] (B : PBasis K p I) (e : J ≃ I) : PBasis K p J :=
 ⟨B.val ∘ e, B.basis.reindex (kQ e.symm), fun a => by
  rw [Basis.reindex_apply, B.basis_apply]; exact iK B.val e a.1⟩
/-- Basis of `Omega_{K/F_p}`. -/
noncomputable def pBasisKaehlerBasis {K I : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] (B : PBasis K p I) : Basis I K Ω[K⁄ZMod p] := .mk (pBK B).1 (pBK B).2
private noncomputable abbrev jt := @pBasisKaehlerBasis
private lemma i3 {K I : Type u} [Field K] {p} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  (B : PBasis K p I) (i) : jt B i = D (ZMod p) K (B.val i) := mk_apply (pBK B).1 _ i
section
variable {K M I : Type u} [Field K] [AddCommGroup M] [Module K M] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [Module (ZMod p) M] [IsScalarTower (ZMod p) K M] (B : PBasis K p I)
  (w : I → M)
noncomputable def pBasisDeriv : Derivation (ZMod p) K M :=
 ((pBasisKaehlerBasis B).constr K w).compDer (D (ZMod p) K)
private lemma cb (i) : pBasisDeriv B w (B.val i) = w i :=
 (congrArg _ (i3 B i).symm).trans ((jt B).constr_basis K w i)
end
/-- Adapted `p`-basis. -/
structure AdaptedPBasis (k F : Type u) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p] where
  (I₀ I₁ J : Type u) (b₀ : I₀ → k) (b₁ : I₁ → k) (sJ : J → F)
  (kBasis : PBasis k p (I₀ ⊕ I₁)) (fBasis : PBasis F p (I₀ ⊕ J))
  (kBasis_val : kBasis.val = Sum.elim b₀ b₁)
  (fBasis_val : fBasis.val = Sum.elim (algebraMap k F ∘ b₀) sJ)
  k_in_b₀ : ∀ c : k, algebraMap k F c ∈ pSpanSubmodule F p (.range (algebraMap k F ∘ b₀))
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F] (p : ℕ)
/-- Adapted `p`-bases. -/
theorem exists_adaptedPBasis [Fact p.Prime] [CharP k p] [CharP F p] :
    Nonempty (AdaptedPBasis k F p) := by
  classical
  let g := algebraMap k F
  obtain ⟨s0, _, hm⟩ := zorn_subset_nonempty {s : Set k | IsPIndep F p (g '' s)}
    (fun _ hc ch ne => ⟨_, ls g hc ch ne, fun _ => Set.subset_sUnion_of_mem⟩) ∅
    (show IsPIndep F p _ from Set.image_empty g ▸ gM fun _ _ h i m => by
      have e (a : ff p (∅ : Set F)) : a = ⟨0, (·.2.elim)⟩ :=
        en (gD (·.2.elim))
      simpa [eq_singleton_iff_unique_mem.mpr ⟨m, fun a _ => (e a).trans (e i).symm⟩, e i,
        a9] using h)
  let e := Equiv.Set.image g s0 g.injective
  obtain ⟨tk, hk, ki, ks⟩ := aR (s := s0) <| gM fun S c hc i hi =>
    en <| (map_eq_zero_iff g g.injective).mp <| congrArg (·.1) <|
      ku hm.prop (kQ e).injective.injOn (fun _ _ => rfl) (c := fun j => ⟨g (c j).1,
        g (pthRoot (c j)), by simp [frobenius_def, ← map_pow, aB]⟩) (by
          rw [← map_zero g, ← hc, map_sum]; exact sum_congr rfl fun _ _ =>
            show g _ * _ = g (_ * _) by
              dsimp [kQ]; rw [iK, map_mul]; simp [e, pMonom, Finsupp.prod])
        hi
  obtain ⟨tF, hf, fi, fs⟩ := aR hm.prop
  refine ⟨⟨s0, ↑(tk \ s0), ↑(tF \ _), (·.1), (·.1), (·.1), b4 (b9 ki ks)
    (Equiv.Set.sumDiffSubset hk), b4 (b9 fi fs) ((e.sumCongr (.refl _)).trans
    (Equiv.Set.sumDiffSubset hf)), by ext (_ | _) <;> rfl, by ext (_ | _) <;> rfl, fun c => jg
    fun hc => by
      rw [Set.range_comp, Subtype.range_coe] at hc; exact hc <| subset_span ⟨⟨.single ⟨_, c,
      hm.eq_of_subset (show IsPIndep F p (g '' insert c s0) from
        Set.image_insert_eq ▸ bP hm.prop hc) (Set.subset_insert c s0) ▸ .inl rfl,
      rfl⟩ 1, kO _⟩, by simp [aK]⟩⟩⟩
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
/-- Jacobi-Zariski map. -/
noncomputable def kaehlerJacobiMap : TensorProduct k F Ω[k⁄ZMod p] →ₗ[F] Ω[F⁄ZMod p] :=
 liftBaseChange F (KaehlerDifferential.map (ZMod p) (ZMod p) k F)
/-- Imperfection module. -/
noncomputable abbrev ImperfectionModule : Type u := ker (kaehlerJacobiMap k F p)
/-- Additive group structure on the imperfection module. -/
noncomputable instance instAddCommGroupImperfectionModule :
    AddCommGroup (ImperfectionModule k F p) := Submodule.addCommGroup _
/-- `F`-module structure on the imperfection module. -/
noncomputable instance instModuleImperfectionModule :
    Module F (ImperfectionModule k F p) := Submodule.module _
end
private abbrev kt := @ImperfectionModule
noncomputable def iEx {I₀ I' : Type u} {p : ℕ} [hp : Fact p.Prime] (α : {α : I₀ →₀ ℕ // IsPExp p α})
  : {β : I₀ ⊕ I' →₀ ℕ // IsPExp p β} := ⟨α.1.mapDomain .inl, Sum.rec (fun i => (mapDomain_apply_of_injective
  Sum.inl_injective α.1 i).symm ▸ α.2 i) fun j => (@mapDomain_of_notMem_range _ _ _ _ Sum.inl α.1
  (.inr j) fun ⟨_, h⟩ => Sum.inl_ne_inr h).symm ▸ hp.1.pos⟩
lemma iEJ {I₀ I' : Type u} {p : ℕ} [Fact p.Prime] : Function.Injective (@iEx I₀ I' p _) :=
 fun _ _ h => en <| gD fun i => by
  simpa [iEx, mapDomain_apply_of_injective Sum.inl_injective] using congrArg (·.1 (.inl i)) h
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p] [CharP F p]
lemma adS [Algebra (ZMod p) F] (A : AdaptedPBasis k F p) (w : A.J → F) (c : k) (x : F) :
    let z := pBasisDeriv A.fBasis (Sum.elim 0 w)
    z (c • x) = c • z x := by
  intro z
  have h0 : z (algebraMap k F c) = 0 := span_induction (fun _ ⟨a, h⟩ => h ▸ (mem_bot (R := F)).mp
    (j2 z ⊥ (v := Subtype.val) (fun y => let ⟨i, e⟩ := y.2; (mem_bot (R := F)).mpr <| e ▸
      (congrArg z (congrFun A.fBasis_val (.inl i)).symm).trans (cb ..)) a.1))
    (map_zero z) (by simp +contextual) (fun d _ _ a => by
      simp [show d • _ = d.1 * _ from rfl, ← aB d, z.leibniz, ip p, a]) (A.k_in_b₀ c)
  simp [smul_def, z.leibniz, h0]
/-- Derivation on `A.sJ`. -/
noncomputable def adaptedDeriv [Algebra (ZMod p) F] (A : AdaptedPBasis k F p) (w : A.J → F) :
  Derivation k F F := let Δ := pBasisDeriv A.fBasis (Sum.elim 0 w)
 ⟨⟨⟨Δ, Δ.map_add⟩, adS A w⟩, Δ.map_one_eq_zero, Δ.leibniz⟩
section
variable (A : AdaptedPBasis k F p)
noncomputable def adaptedCoordDeriv (j : A.J) : Derivation k F F :=
 let _ := Classical.decEq A.J; @adaptedDeriv k F _ _ _ p _ _ _ (ZMod.algebra F p) A (Pi.single j 1)
private noncomputable abbrev iW := @adaptedCoordDeriv
private lemma jT [DecidableEq A.J] (j i) : iW A j (A.sJ i) = if i = j then 1 else 0 := by
  let _ := ZMod.algebra F p; let _ := Classical.decEq A.J
  exact ((congrArg (pBasisDeriv A.fBasis _) (congrFun A.fBasis_val (.inr i)).symm).trans
    (cb A.fBasis _ _)).trans (by by_cases h : i = j <;> simp [h])
lemma adK : LinearIndependent F (D k F <| A.sJ ·) ∧
  ⊤ ≤ span F (.range (D k F <| A.sJ ·)) := ⟨gM fun _ _ hc j hj => by
   classical simpa [jT, hj] using congrArg (iW A j).liftKaehlerDifferential hc,
  lO k A.fBasis _ fun q => A.fBasis_val ▸ q.rec
   (fun _ => show D k F (algebraMap k F _) ∈ _ by simp) fun j => subset_span ⟨j, rfl⟩⟩
/-- Basis of `Omega_{F/k}`. -/
noncomputable def adaptedKaehlerBasis : Basis A.J F Ω[F⁄k] := .mk (adK A).1 (adK A).2
private lemma aw (j) : adaptedKaehlerBasis A j = D k F (A.sJ j) :=
 mk_apply (adK A).1 _ j
private lemma bx (x) (j) :
  (adaptedKaehlerBasis A).repr (D k F x) j = iW A j x := by
 classical simpa using LinearMap.congr_fun ((adaptedKaehlerBasis A).ext fun _ => by
  rw [Basis.coord_apply, repr_self, single_apply, aw,
   Derivation.liftKaehlerDifferential_comp_D, jT] :
   (adaptedKaehlerBasis A).coord j = (iW A j).liftKaehlerDifferential) (D k F x)
noncomputable def b1M (r : A.I₁) : {α : A.I₀ →₀ ℕ // IsPExp p α} →₀ F :=
 mapRange pthRoot rt0 (comapDomain iEx (A.fBasis.basis.repr (algebraMap k F (A.b₁ r))) iEJ.injOn)
noncomputable def b₁Coeff (r : A.I₁) : {α : A.I₀ →₀ ℕ // IsPExp p α} →₀ F := b1M A r
private lemma jG (α) : pMonom (algebraMap k F ∘ A.b₀) α = algebraMap k F (pMonom A.b₀ α) := by
 simp [pMonom, Finsupp.prod]
private lemma b7 (r) : algebraMap k F (A.b₁ r) =
    (b₁Coeff A r).sum fun a e => e ^ p * pMonom (algebraMap k F ∘ A.b₀) a.1 := by
  classical
  let B := A.fBasis.basis; let f := algebraMap k F; let g := f ∘ A.b₀
  have pm a : B (iEx a) = pMonom g a.1 := by
    rw [A.fBasis.basis_apply, A.fBasis_val]; exact iK _ Sum.inl _
  have eq := mapDomain_comapDomain _ iEJ (B.repr (f (A.b₁ r))) fun u hu =>
    jg fun h => mem_support_iff.mp hu <| span_induction (fun _ ⟨v, hv⟩ => by
        choose ix hix using fun z : Set.range g => z.2; let m := v.1.mapDomain ix
        dsimp only at hv; rw [← hv, show pMonom (·.1) v.1 = pMonom g m from
          (Finsupp.prod_congr fun x _ => congrArg (· ^ v.1 x) (hix x).symm).trans
            (iK g ix v.1).symm,
          bg p, ← pm ⟨_, bV hp.1.pos m⟩, show _ ^ p * _ =
            (⟨_, _, rfl⟩ : d7 F p) • _ from rfl]; simp [show _ ≠ u from (h ⟨_, ·⟩)])
        (by simp) (by simp +contextual) (by simp +contextual) (A.k_in_b₀ _)
  conv_lhs => rw [← gz B (f (A.b₁ r)), ← eq,
    sum_mapDomain_index (by simp) fun _ _ _ => add_smul ..]
  rw [b₁Coeff, b1M, sum_mapRange_index (by simp [hp.1.ne_zero])]
  exact Finsupp.sum_congr fun _ _ => by simp [aB, pm]; rfl
end
section
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
  (A : AdaptedPBasis k F p)
lemma imM (r : A.I₁) : (pBasisKaehlerBasis A.kBasis).baseChange F (.inr r) - ((b₁Coeff A r).sum fun
  a e => e ^ p • (1 ⊗ₜ D (ZMod p) k (pMonom A.b₀ a.1))) ∈ ker (kaehlerJacobiMap k F p) := by
 simp [mem_ker, i3, A.kBasis_val, kaehlerJacobiMap, b7 A r,
  Finsupp.sum, leibniz, ip p, jG]
lemma adI :
  let iv (r : A.I₁) : ImperfectionModule k F p := ⟨_, imM A r⟩
  LinearIndependent F iv ∧ ⊤ ≤ span F (.range iv) := by
 classical
 intro iv; let B := jt A.kBasis; let bk := B.baseChange F
 have hr r q : bk.repr (iv r).1 (.inr q) = if r = q then 1 else 0 := by
  have h0 a : B.repr (D (ZMod p) k (pMonom A.b₀ a)) (.inr q) = 0 := (mem_bot (R := k)).mp <|
   j2 ((B.coord (.inr q)).compDer (D (ZMod p) k)) ⊥ (fun i => (mem_bot (R := k)).mpr <| by
    simp [show D (ZMod p) k (A.b₀ i) = B (.inl i) by simp [B, i3, A.kBasis_val]]) a
  simp [iv, bk, B, Finsupp.sum, Basis.baseChange_repr_tmul, h0, single_apply]
 refine ⟨gM fun _ _ hc r h => by
  simpa [hr, h] using congrArg (bk.repr ·.1 (.inr r)) hc, fun w _ => ?_⟩
 let u : kt k F p := (comapDomain .inr (bk.repr w.1) Sum.inr_injective.injOn).sum (fun r c =>
  c • iv r); set z := w.1 - u.1; let pr := (jt A.fBasis).constr F (Sum.elim (bk ∘ .inl) 0)
 suffices z = 0 from en (sub_eq_zero.mp this) ▸
  sum_mem _ fun r _ => smul_mem _ _ (subset_span ⟨r, rfl⟩)
 rw [← show pr (kaehlerJacobiMap k F p z) = 0 by simp [z, mem_ker.mp w.2, mem_ker.mp u.2],
  ← gz bk z, Finsupp.sum, map_sum, map_sum]
 exact sum_congr rfl <| Sum.rec
  (fun i _ => by simp [pr, show kaehlerJacobiMap k F p (bk (.inl i)) = jt A.fBasis (.inl i) by
   simp [kaehlerJacobiMap, bk, B, i3, A.kBasis_val, A.fBasis_val]])
  fun q _ => by by_cases h : bk.repr w.1 (.inr q) = 0 <;> simp [z, u, Finsupp.sum, hr, h]
/-- Basis of imperfection. -/
noncomputable def adaptedImperfBasis : Basis A.I₁ F (ImperfectionModule k F p) :=
 .mk (v := fun r => ⟨_, imM A r⟩) (adI A).1 (adI A).2
private noncomputable abbrev ic := @adaptedImperfBasis
/-- Separability iff. -/
theorem isMacLaneSeparable_iff_imperfection : (IsMacLaneSeparable k F ↔ IsEmpty A.I₁) ∧
    (IsMacLaneSeparable k F ↔ Subsingleton (ImperfectionModule k F p)) := by
  classical
  let g := algebraMap k F
  have h1 : IsMacLaneSeparable k F ↔ IsEmpty A.I₁ := ⟨fun hs => ⟨fun r => by
      let c := b₁Coeff A r; let S := c.support; let e := S.equivFin.symm; let B := A.kBasis.basis
      exact one_ne_zero <| hs p hp.1 (cases (-A.b₁ r) fun j => pMonom A.b₀ (e j).1.1)
        (cases 1 fun j => c (e j).1) (fun x hx => by
          let r0 : ff p (A.I₀ ⊕ A.I₁) := ⟨.single (.inr r) 1, kO _⟩
          have nr u : iEx u ≠ r0 := fun h => by
            simpa [iEx, r0, mapDomain_of_notMem_range] using congrArg (·.1 (.inr r)) h
          have br v := congrArg (fun z => (B.repr z v).1) <|
            show (-⟨x 0 ^ p, _, rfl⟩ : d7 k p) • B r0 +
              ∑ j, (⟨x j.succ ^ p, _, rfl⟩ : d7 k p) • B (iEx (e j).1) = 0 by
            rw [← hx, sum_univ_succ]; simp [B, r0, iEx, A.kBasis.basis_apply, A.kBasis_val,
              aK, iK]; rfl
          exact fun i => eq_zero_of_pow_eq_zero (n := p) <|
            cases (neg_eq_zero.mp <| by simpa [single_apply, nr] using br r0) (fun j => by
            simpa [single_apply, (nr _).symm, iEJ.eq_iff] using br (iEx (e j).1)) i)
        (by rw [sum_univ_succ]; simp only [cases_zero, cases_succ, one_pow, one_mul,
              map_neg, b7 A r, Finsupp.sum, jG, neg_add_eq_zero]
            exact (sum_coe_sort S _).symm.trans
              (e.sum_comp fun u : S => c u.1 ^ p * g (pMonom A.b₀ u.1.1)).symm) 0⟩,
    fun _ q hq hc _ a y hli hs i => by
      cases CharP.eq k ‹CharP k p› hc; let Kp := d7 k p; let Fp := d7 F p
      let _ : Algebra Kp Fp := ((g.comp Kp.subtype).codRestrict Fp fun ⟨_, r, e⟩ => show g _ ∈ Fp
        from ⟨g r, by simp [g, ← e, frobenius_def, ← map_pow]⟩).toAlgebra
      let B0 := b4 A.kBasis (Equiv.sumEmpty A.I₀ A.I₁).symm; let rp := B0.basis.repr
      let yp j : Fp := ⟨y j ^ p, _, rfl⟩
      let vr := (Basis.ofVectorSpace Kp Fp).repr; let fb := A.fBasis.basis
      have hb j v : y j ^ p * g (rp (a j) v • B0.basis v) =
          (rp (a j) v • yp j) • fb (iEx v) := by
        rw [show rp (a j) v • _ = (rp (a j) v).1 * _ from rfl, map_mul, B0.basis_apply,
          show B0.val = A.b₀ from funext (congrFun A.kBasis_val <| .inl ·), ← jG,
          A.fBasis.basis_apply, A.fBasis_val, show pMonom _ (iEx v).1 = pMonom (g ∘ A.b₀) v.1 from
            iK _ Sum.inl _]; exact (mul_left_comm ..).trans (mul_assoc ..).symm
      have hu u : ∑ j, rp (a j) u • yp j = 0 := en <| by
        rw [AddSubmonoidClass.coe_finsetSum]; refine (sum_congr rfl fun j _ => ?_).trans (show ∑ j,
          (fb.repr (y j ^ p * g (a j)) (iEx u)).1 = 0 by
            simpa [g] using congrArg (fun z => (fb.repr z (iEx u)).1) hs)
        conv_rhs => rw [← gz B0.basis (a j)]
        simp only [Finsupp.sum, map_sum, mul_sum, show B0.basis.repr = rp from rfl, hb,
          finsetSum_apply, map_smul, repr_self, Finsupp.smul_apply, single_apply,
          iEJ.eq_iff, smul_eq_mul]; by_cases e : rp (a j) u = 0 <;> simp [e]
      refine eq_zero_of_pow_eq_zero (congrArg (·.1) (show yp i = 0 from vr.injective <| gD
        fun m => en <| by
          simpa [aB, hq.ne_zero] using congrArg (· ^ p) (hli (fun j =>
            pthRoot (vr (yp j) m)) (rp.injective <| gD fun u => en <| by
              simpa [show ∀ j, pthRoot (vr (yp j) m) ^ p * a j = vr (yp j) m • a j from fun _ =>
                by rw [aB]; rfl, mul_comm (rp (a _) u).1] using
                  congrArg (fun z => (vr z m).1) (hu u)) i)))⟩
  let ib := ic A
  exact ⟨h1, h1.trans ⟨fun _ => ib.repr.toEquiv.subsingleton, fun _ => ⟨(ib.ne_zero · (elim _ 0))⟩⟩⟩
end
private lemma bv [Algebra (ZMod p) k] [Algebra (ZMod p) F]
  [IsScalarTower (ZMod p) k F] (hsep : IsMacLaneSeparable k F) (A : AdaptedPBasis k F p) :
  IsEmpty A.I₁ := (isMacLaneSeparable_iff_imperfection A).1.mp hsep
end
section
private noncomputable abbrev kz := @yonedaAlgebraEquivBarCohomology
private abbrev ko := @yonedaAlgebraEquivBarCohomology_of
private noncomputable abbrev iH := @hochschildCoboundary
private abbrev i4 := @ag
private noncomputable abbrev ef := @normChainGen
private abbrev j3 := @aH
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F]
private lemma jk {α} (v : Fin 1 -> α) : v = ![v 0] := funext fun i => by rw [elim i 0]; rfl
private lemma gX {α} (v : Fin 2 -> α) : v = ![v 0, v 1] := funext (by fin_cases · <;> rfl)
private lemma jR {n} {f g : barCocycles k F n} (h : f.1 = g.1) :
  (j1 f : BarHH k F n) = j1 g := congrArg _ (en h)
private def dx (g : F -> F) (x y : F) : F := x * g y - g (x * y) + y * g x
private lemma bi (g : BarCochain k F 1) (x y : F) :
  hochschildCoboundary k F 1 g ![x, y] = x * g ![y] - g ![x * y] + y * g ![x] := by
 rw [i4, sum_univ_one, jk (tailTuple _), jk (contractTuple 0 _),
  jk (initTuple _)]; simp [tailTuple, contractTuple, initTuple]; ring
private abbrev jX := @bi
private lemma ke {g : BarCochain k F 2} (f : F →ₗ[k] F) (h : ∀ x y, dx f x y = g ![x, y]) :
  g ∈ barCoboundaries k F 2 := ⟨ofSubsingleton k F F 0 f, ia fun v =>
 gX v ▸ (jX _ (v 0) (v 1)).trans (h ..)⟩
private lemma cM (f : barCocycles k F 1) (x y) :
  f.1 ![x * y] = x * f.1 ![y] + y * f.1 ![x] := eq_of_sub_eq_zero <| by
 rw [← neg_eq_zero, ← (congr($(f.2) ![x, y]) : iH k F 1 f.1 _ = 0),
  jX]; ring
private lemma c8 (f : barCocycles k F 2) (x y z) :
  x * f.1 ![y, z] - f.1 ![x * y, z] + f.1 ![x, y * z] - z * f.1 ![x, y] = 0 := by
 rw [← (congr($(f.2) ![x, y, z]) : iH k F 2 f.1 _ = 0), i4, sum_univ_two,
  gX (tailTuple _), gX (contractTuple 0 _), gX (contractTuple 1 _), gX (initTuple _)]
 simp [tailTuple, contractTuple, initTuple]; ring
noncomputable def derivationToBarCochain (Δ : Derivation k F F) : BarCochain k F 1 :=
 ofSubsingleton k F F 0 Δ.toLinearMap
private noncomputable abbrev iV := @derivationToBarCochain
lemma dBC (d : Derivation k F F) : derivationToBarCochain d ∈ barCocycles k F 1 :=
 ia fun v => by
 rw [gX v, jX]; simp [derivationToBarCochain, d.leibniz]
section
variable {p : ℕ} [Algebra (ZMod p) k] [Algebra (ZMod p) F] (b : Basis (Option ι) k F)
  (d : Derivation (ZMod p) k F)
private noncomputable def ej : F →+ F := .mk' (fun x => (b.repr x).sum (b · * d ·)) fun _ _ => by
  rw [map_add, sum_add_index' (by simp) fun _ _ _ => by rw [map_add, mul_add]]
private lemma jU (a : k) (x : F) : ej b d (a • x) = algebraMap k F a * ej b d x + x * d a := by
  conv_rhs => arg 2; arg 1; rw [← gz b x]
  change (b.repr (a • x)).sum (b · * d ·) = _
  rw [map_smul, sum_of_support_subset _ support_smul _ (by simp)]
  simp only [ej, AddMonoidHom.mk'_apply, Finsupp.smul_apply, smul_eq_mul, d.leibniz,
    smul_def, Finsupp.sum, mul_sum, sum_mul, ← jb]
  exact sum_congr rfl fun _ _ => by ring
private noncomputable def eY : BarCochain k F 2 := ⟨fun v => dx (ej b d) (v 0) (v 1),
 @fun c _ i _ _ => by cases elim c _; fin_cases i <;> simp [dx, add_mul, mul_add] <;> ring,
 @fun c _ i _ _ => by cases elim c _; fin_cases i <;> simp [dx, jU] <;>
  simp only [smul_def] <;> ring⟩
private lemma jl : eY b d ∈ barCocycles k F 2 ∧ IsSymmetricTwoCochain (eY b d) ∧
    (b none = 1 -> IsNormCochain k F 2 (eY b d)) :=
  ⟨ia fun _ => by rw [i4, sum_univ_two]; simp [eY,
      dx, tailTuple, contractTuple, initTuple, mul_assoc]; ring,
    fun x y => show dx _ x y = dx _ y x by simp only [dx, mul_comm x y]; abel,
    fun hb _ i h => by have : ej b d 1 = 0 := by rw [← hb]; simp [ej]
                       fin_cases i <;> simp_all [eY, dx]⟩
end
noncomputable def cartierElemChain (b : Basis (Option ι) k F) (p : ℕ) (e : F) :
  NormChain b 2 := ∑ l ∈ Ico 1 p, e ^ (p - 1 - l) • normChainGen b 2 1 ![e, e ^ l]
private lemma b3 (b : Basis (Option ι) k F) (hb : b none = 1) (x y) : normDiff b 1
  (ef b 2 1 ![x, y]) = x • ef b 1 1 ![y] - ef b 1 1 ![x * y] + y • ef b 1 1 ![x] :=
  aI b hb fun _ hf => by
  rw [← af b hb hf, j3 b hb (ao hf),
   one_mul, jX]; simp [j3 b hb hf]
variable (k F)
lemma dBB : Bijective fun d : Derivation k F F => barHHMk (derivationToBarCochain d) (dBC d) := ⟨fun
  u v h => Derivation.ext fun x => sub_eq_zero.mp <| by
   obtain ⟨_, hg⟩ : iV u - iV v ∈ barCoboundaries k F 1 :=
    (mk_eq_zero ((barCoboundaries k F 1).comap _)).mp (sub_eq_zero.mpr h)
   simpa [iV, derivationToBarCochain, i4,
    elim (tailTuple ![x]) (initTuple ![x])] using congr($hg ![x]).symm,
  fun z => Quotient.inductionOn' z fun f =>
   have m1 (a : F) : update (0 : Fin 1 → F) 0 a = ![a] := jk _
   ⟨.mk' ⟨⟨(f.1 ![·]), fun x y => by simpa only [m1] using f.1.map_update_add 0 0 x y⟩,
    fun c x => by simpa [m1] using f.1.map_update_smul 0 0 c x⟩ (cM f),
   jR (ia fun v => congrArg f.1 (jk v).symm)⟩⟩
/-- Derivations as `BarHH^1`. -/
noncomputable def derivationEquivBarHHOne : Derivation k F F ≃ₗ[F] BarHH k F 1 := .ofBijective ⟨⟨fun
  Δ => barHHMk (derivationToBarCochain Δ) (dBC Δ), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (dBB k F)
end
/-- Derivations as `HH^1`. -/
noncomputable def derivationEquivHHOne (k F : Type u) [Field k] [Field F] [Algebra k F] : Derivation
  k F F ≃ₗ[F] HH k F 1 := (derivationEquivBarHHOne k F).trans (yonedaLinearEquivBarHH k F 1).symm
/-- Order-`2` Hasse-Schmidt. -/
def HasOrderTwoHasseSchmidt {k F : Type u} [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k
  F F) : Prop := ∃ E : F →ₗ[k] F, E 1 = 0 ∧ ∀ x y, E (x * y) = x * E y + y * E x + D x * D y
private def kA {k F} [CommRing k] [CommRing F] [Algebra k F] (d : Derivation k F F) (E : F -> F) :=
 (∀ x y, E (x + y) = E x + E y) ∧ ∀ x y, E (x * y) = x * E y + y * E x + d x * d y
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
section
variable {p : ℕ} [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
private lemma lf (L : F ⊗[k] Ω[k⁄ZMod p] →ₗ[F] F) (h : ∀ w : kt k F p, L w.1 = 0) :
    ∃ d : Derivation (ZMod p) F F, ∀ a, L (1 ⊗ₜ D (ZMod p) k a) = d (algebraMap k F a) :=
  let e := (kaehlerJacobiMap k F p).quotKerEquivRange
  let ⟨M, hM⟩ := (liftQ _ L (fun _ m => h ⟨_, m⟩) ∘ₗ e.symm.toLinearMap).exists_extend
  ⟨M.compDer (D (ZMod p) F), fun a => by
    have q := congr($hM ⟨_, 1 ⊗ₜ D _ k a, rfl⟩).symm; rw [LinearMap.comp_apply, coe_toLinearMap,
      show e.symm ⟨_, _, rfl⟩ = j1 _ from e.symm_apply_eq.mpr rfl] at q
    exact q.trans (by simp [kaehlerJacobiMap]; rfl)⟩
private noncomputable def gg (L : F ⊗[k] Ω[k⁄ZMod p] →ₗ[F] F) :=
 ((L.restrictScalars k).comp (TensorProduct.mk k F _ 1)).compDer (D (ZMod p) k)
variable (k F p)
lemma exW : ∃ E : Dual F (ImperfectionModule k F p) →ₗ[F] BarHH k F 2, ∀ g (L : F ⊗[k] Ω[k⁄ZMod p]
    →ₗ[F] F) (q : F →+ F) (f : barCocycles k F 2), (∀ w : ImperfectionModule k F p, L w.1 = g w) →
    (∀ (a : k) x, q (a • x) = algebraMap k F a * q x + x * L (1 ⊗ₜ D (ZMod p) k a)) → (∀ x y, f.1
    ![x, y] = x * q y - q (x * y) + y * q x) → E g = Submodule.Quotient.mk f := by
  obtain ⟨_, b, _⟩ := exists_normBasis k F
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (LinearMap.id : kt k F p →ₗ[F] _)
  let d (g : Dual F _) := gg (g.comp P)
  have wc (r : F) u v : eY b (d (r • u + v)) = r • eY b (d u) + eY b (d v) := by
    have wp x : ej b (d (r • u + v)) x = r * ej b (d u) x + ej b (d v) x := by
      simp only [ej, AddMonoidHom.mk'_apply, Finsupp.sum, mul_sum, ← jb]
      exact sum_congr rfl fun _ _ => show b _ * (r * u _ + v _) = r * (_ * u _) + _ * v _ by ring
    exact ia fun _ => show dx _ _ _ = r * dx _ _ _ + dx _ _ _ by
      simp only [dx, wp]; ring
  exact ⟨⟨⟨fun g => barHHMk (eY b (d g)) (jl ..).1, fun u v => jR (by simpa using wc 1 u v)⟩,
    fun r u => jR <| by
      simpa [show eY b (d 0) = 0 by ext; simp [eY, dx, ej, d, gg]] using wc r u 0⟩,
    fun g L q f hL hs hf =>
    let ⟨z, hz⟩ := lf (g.comp P - L) fun w =>
      sub_eq_zero.mpr ((congrArg g congr($hP w)).trans (hL w).symm)
    (Submodule.Quotient.eq _).mpr <| ke ⟨⟨fun x => ej b (d g) x - q x - z x, fun _ _ => by
        simp only [map_add]; ring⟩, fun a x => show ej b _ (a • x) - q (a • x) - z (a • x) = _ by
        rw [jU, hs, show d g a = _ from sub_eq_iff_eq_add.mp (hz a), smul_def a x,
          z.leibniz]; simp [smul_def]; ring⟩
      fun x y => show dx (fun t => ej b _ t - q t - z t) x y = dx _ x y - f.1 ![x, y] by
        simp only [dx, hf, z.leibniz]; ring⟩
/-- Witt map into `BarHH^2`. -/
noncomputable def wittBarEmbed : Dual F (ImperfectionModule k F p) →ₗ[F] BarHH k F 2 :=
 Classical.choose (exW k F p)
/-- Witt map into `HH^2`. -/
noncomputable def wittEmbed : Dual F (ImperfectionModule k F p) →ₗ[F] HH k F 2 :=
 (yonedaLinearEquivBarHH k F 2).symm.toLinearMap.comp (wittBarEmbed k F p)
end
noncomputable def cartierCycle {ι : Type u} {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
  (A : AdaptedPBasis k F p) (b : Basis (Option ι) k F) (r : A.I₁) : NormChain b 2 :=
 -(b₁Coeff A r).sum fun a e => algebraMap k F (pMonom A.b₀ a.1) • cartierElemChain b p e
private lemma k1 {ι : Type u} {p} [hp : Fact p.Prime] [CharP k p] [CharP F p] [Algebra (ZMod p) k]
    [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F] (A : AdaptedPBasis k F p) (b : Basis (Option
    ι) k F) (hb : b none = 1) (L : _ →ₗ[F] F) (r) : normDiff b 1 (cartierCycle A b r) = 0 ∧ normPair
    b 2 (eY b (gg L)) (cartierCycle A b r) = L (ic A r).1 := by
  have cc {M : Type u} [AddCommGroup M] [Module F M] (P : _ →ₗ[F] M) (f : F →+ M) (d : k -> M)
      (h1 : f 1 = 0) (hs : ∀ (a : k) x, f (a • x) = algebraMap k F a • f x + x • d a)
      (hg : ∀ x y, P (ef b 2 1 ![x, y]) = x • f y - f (x * y) + y • f x) :
      P (cartierCycle A b r) = d (A.b₁ r) -
        (b₁Coeff A r).sum fun a e => e ^ p • d (pMonom A.b₀ a.1) := by
    have hl e : P (cartierElemChain b p e) = -f (e ^ p) := by
      let t l := e ^ (p - l) • f (e ^ l)
      rw [cartierElemChain, map_sum, sum_congr rfl fun l m => show _ = t 1 - (t (l + 1) - t l) by
          have := (mem_Ico.mp m).2; rw [map_smul, hg, ← pow_succ']
          simp only [t, pow_one, smul_add, smul_sub, smul_smul, ← pow_succ, ← pow_add,
            show p - 1 - l + 1 = p - l by omega, show p - 1 - l + l = p - 1 by omega]
          rw [Nat.sub_sub, add_comm 1 l]; abel,
        sum_sub_distrib, sum_const, Nat.card_Ico, sum_Ico_sub t hp.1.one_le, sub_sub_eq_add_sub,
        ← succ_nsmul, Nat.sub_add_cancel hp.1.one_le, ← Nat.cast_smul_eq_nsmul F]; simp [t]
    rw [cartierCycle, Finsupp.sum, map_neg, map_sum, sum_congr rfl fun a _ =>
      (map_smul ..).trans <| by rw [hl, smul_neg, eq_sub_of_add_eq (hs (pMonom A.b₀ a.1) _).symm],
      sum_neg_distrib, neg_neg, sum_sub_distrib, ← map_sum, show ∑ a ∈ _, _ = A.b₁ r • (1 : F)
        by simp [smul_def, b7 A r, Finsupp.sum, jG, mul_comm], hs, h1]
    simp [Finsupp.sum]
  exact ⟨(cc (normDiff b 1) (.mk' (ef b 1 1 ![·]) fun _ _ => by
        ext; simp [ef, normChainGen, jp]) 0
      (bu b hb 1 1 ![1] 0 rfl) (fun _ _ => by
        ext; simp [ef, normChainGen, jp]; simp [smul_def])
      (b3 b hb)).trans (by simp [Finsupp.sum]),
    (cc (normPair b 2 _) (ej b _) (gg L) (by simp [← hb, ej]) (jU b _) fun _ _ =>
      (j3 b hb ((jl b _).2.2 hb) ..).trans (one_mul _)).trans
      (by simp [adaptedImperfBasis, Finsupp.sum, i3, A.kBasis_val, gg])⟩
private lemma j7 [CharP k 2] [CharP F 2] (d : Derivation k F F) : ∃ E : F -> F, kA d E := by
  open Polynomial in
  let _ := Fact.mk Nat.prime_two; obtain ⟨A⟩ := exists_adaptedPBasis k F 2
  let B := A.fBasis; let I := Ideal.span {(X : F[X]) ^ 3}; let m3 := Ideal.Quotient.mk I
  have ik {i} (h : i < 3) q (m : q ∈ I) : q.coeff i = 0 :=
    let ⟨_, e⟩ := Ideal.mem_span_singleton.mp m; by simp [e, coeff_X_pow_mul', h.not_ge]
  let cf i h : (F[X] ⧸ I) →ₗ[F] F := liftQ (I.restrictScalars F) (lcoeff F i) (ik h)
  let c0 := Ideal.Quotient.lift I constantCoeff (ik (by omega))
  let g u := m3 (C u + C (d u) * X)
  have gp u : g u ^ 2 = m3 (C u ^ 2 + C (d u) ^ 2 * X ^ 2) := by
    rw [← map_pow, add_pow_char, mul_pow]
  have rt {c : d7 F 2} {x} (h : x ^ 2 = c.1) : pthRoot c = x :=
    frobenius_inj F 2 ((aB c).trans h.symm)
  let f0 (c : d7 F 2) := g (pthRoot c) ^ 2
  obtain ⟨Q, ha, hv⟩ := k8 B c0 ⟨⟨⟨f0, by simp [f0, g, rt (c := 1) (one_pow 2)]⟩, fun u v =>
      let a := pthRoot u; let b := pthRoot v;
      (congrArg (g · ^ 2) (rt (c := u * v) (x := a * b) <| by
          rw [mul_pow, aB, aB]; rfl)).trans <| by
        simp only [f0, gp]; rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact ⟨-C (d a * d b) ^ 2 * X, by
          simp only [a, b, d.leibniz, smul_eq_mul, C_add, C_mul, add_pow_char, mul_pow]; ring⟩⟩,
    by simp [f0, g, rt0], fun _ _ => by
      simp only [f0, di, gp, C_add, map_add d, add_pow_char]
      rw [← map_add, add_mul, add_add_add_comm]⟩
    (g ∘ B.val) (fun _ => (congrArg c0 (gp _)).trans
      (show constantCoeff (C _ ^ 2 + _) = _ by rw [map_add, ← C_pow]; simp [aB]))
    (fun _ => show constantCoeff (C _ + _) = _ by simp)
    fun _ => congrArg (g · ^ 2) (rt rfl).symm
  let c1 := cf 1 (by omega); let _ := ZMod.algebra F 2
  let o u := (Q u).out; have ho u : m3 (o u) = Q u := Ideal.Quotient.mk_out _
  have oc i h u : (o u).coeff i = cf i h (Q u) := congrArg (cf i h) (ho u)
  have o0 u : (o u).coeff 0 = u := (congrArg c0 (ho u)).trans (ha u)
  have om i h u v : cf i h (Q (u * v)) = (o u * o v).coeff i :=
    by rw [map_mul, ← ho u, ← ho v, ← map_mul]; rfl
  have hb x : c1 (Q x) = d x := sub_eq_zero.mp <| by
    let δ := iC (S := ZMod 2) (fun u => c1 (Q u) - d u) (by simp [sub_add_sub_comm])
      (fun _ _ => by
        dsimp only [c1]; rw [om 1 (by omega)]
        simp [coeff_mul, Nat.antidiagonal_succ, o0, oc 1 (by omega), d.leibniz]; ring)
      fun | ⟨0, _⟩ => by
            change c1 (Q (algebraMap _ _ 0)) - d (algebraMap _ _ 0) = 0
            rw [map_zero, map_zero, map_zero, map_zero, sub_self]
          | ⟨1, _⟩ => by
            change c1 (Q (algebraMap _ _ 1)) - d (algebraMap _ _ 1) = 0
            rw [map_one, map_one, d.map_one_eq_zero, sub_zero]
            exact show (C (1 : F)).coeff 1 = 0 from coeff_C_succ
    rw [← gz B.basis x, Finsupp.sum]; refine (map_sum δ ..).trans (sum_eq_zero fun a _ =>
      show δ ((_ : d7 F 2).1 * _) = 0 by
        rw [← aB, δ.leibniz, ip 2, B.basis_apply, (mem_bot (R := F)).mp <| j2 δ ⊥
          (fun i => (mem_bot (R := F)).mpr <| sub_eq_zero.mpr <| (congrArg c1 (hv i)).trans
            (show (C _ + C _ * X).coeff 1 = _ by simp)) a.1]; simp)
  exact ⟨(cf 2 (by omega) <| Q ·), by simp, fun _ _ => by
    dsimp only; rw [om 2 (by omega)]; simp [coeff_mul, Nat.antidiagonal_succ, o0, oc 1 (by omega),
      oc 2 (by omega),
      show cf 1 _ = c1 from rfl, hb]; ring⟩
end
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
/-- Witt non-nilpotence. -/
theorem wittEmbed_injective_and_not_isNilpotent (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p]
    [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F] : Function.Injective
    (wittEmbed k F p) ∧ ∀ g : Dual F (ImperfectionModule k F p), g ≠ 0 → ¬ IsNilpotent (of (HH k F)
    2 (wittEmbed k F p g)) := by
  obtain ⟨A⟩ := exists_adaptedPBasis k F p; obtain ⟨_, b, hb⟩ := exists_normBasis k F
  let ib := ic A
  have hn (g : Dual F _) (hg : g ≠ 0) : ¬ IsNilpotent (of (HH k F) 2 (wittEmbed k F p g)) := by
    obtain ⟨r, hr⟩ := Classical.not_forall.mp (hg <| ib.ext ·)
    obtain ⟨L, hL⟩ := g.exists_extend; have hw := jl b (gg L); obtain ⟨c1, c2⟩ := k1 A b hb L r
    exact (kz k F).symm_apply_eq.mpr ((congrArg (of (BarHH k F) 2) ((apply_symm_apply
      (yonedaLinearEquivBarHH k F 2) _).trans <| h7 (exW k F p) g L (ej b _)
        ⟨_, hw.1⟩ (congr($hL ·)) (jU b _) fun _ _ => rfl).symm).trans
      (ko ..).symm) ▸
      (symmetric_cocycle_not_isNilpotent b hb hw.1 (hw.2.2 hb) hw.2.1 c1
        (by rwa [c2, show L (ib r).1 = g _ from congr($hL _)])).2
  exact ⟨fun _ _ h => sub_eq_zero.mp (jg (hn _ · ⟨1, by simp [h]⟩)), hn⟩
/-- Odd-char dichotomy. -/
theorem degreeOne_hasseSchmidt_dichotomy_odd (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p]
    (p2 : p ≠ 2) (D : Derivation k F F) :
    (of (HH k F) 1 (derivationEquivHHOne k F D)) ^ 2 = 0 :=
  have h2 : (2 : F) ≠ 0 := fun h => p2 <| (Nat.prime_two.eq_one_or_self_of_dvd p
    ((CharP.cast_eq_zero_iff F p 2).mp h)).resolve_left hp.1.ne_one
  (kz k F).injective <| by
    rw [map_zero, sq, map_mul, ko, derivationEquivHHOne,
      trans_apply, apply_symm_apply, of_mul_of]
    refine (congrArg (of (BarHH k F) 2) <| (mk_eq_zero _).mpr <|
      ke (-(2 : F)⁻¹ • (D.toLinearMap ∘ₗ D.toLinearMap)) fun x y => ?_).trans (map_zero _)
    exact
    (by dsimp [dx]; simp only [D.leibniz, map_add, smul_eq_mul]; ring :
      _ = (2 : F)⁻¹ * (2 * (D x * D y))).trans (inv_mul_cancel_left₀ h2 _)
variable [CharP k 2] [CharP F 2] [Algebra (ZMod 2) k] [Algebra (ZMod 2) F]
  [IsScalarTower (ZMod 2) k F]
private noncomputable def gV {d : Derivation k F F} {E} (h : kA d E) :=
 liftBaseChange F (mk' ((AddMonoidHom.mk' (E <| algebraMap k F ·) fun a b =>
  h.1 _ _ ▸ congrArg E (map_add _ a b)).toZModLinearMap 2) fun _ _ => by
   simp [h.2, smul_def]).liftKaehlerDifferential
omit [CharP k 2] in
private lemma jA {d : Derivation k F F} {E} (h : kA d E) :
    wittBarEmbed k F 2 ((gV k F h).comp (Submodule.subtype _)) =
      barHHMk (barCup (iV d) (iV d)) (barCup_cocycle (dBC d) (dBC d)) :=
  h7 (exW k F 2) _ (gV k F h) (.mk' E h.1) _ (fun _ => rfl)
    (fun _ _ => by simp [smul_def, h.2, gV]) fun x y => (show dx E x y = d x * d y by
      rw [dx, h.2, sub_eq_add]; exact (by ring : _ = 2 * (x * E y + y * E x) +
        d x * d y).trans (by simp [two_eq_zero])).symm
private abbrev kX := @wittEmbed_injective_and_not_isNilpotent
private lemma jz {a b} (h : wittBarEmbed k F 2 a = wittBarEmbed k F 2 b) : a = b :=
 let _ := Fact.mk Nat.prime_two; (kX k F 2).1
  (congrArg (yonedaLinearEquivBarHH k F 2).symm h)
lemma exQ : ∃ q : Derivation k F F →ₛₗ[frobenius F 2] Dual F (ImperfectionModule k F 2), ∀ d,
    wittBarEmbed k F 2 (q d) = barHHMk (barCup (derivationToBarCochain d) (derivationToBarCochain
    d)) (barCup_cocycle (dBC d) (dBC d)) := by
  choose _ hF using j7 (k := k) (F := F)
  exact ⟨⟨⟨fun d => (gV k F (hF d)).comp (Submodule.subtype _), fun u v => jz k F <| by
      simp only [map_add, jA]; refine (Submodule.Quotient.eq _).mpr
        (ke (u.toLinearMap ∘ₗ v.toLinearMap) fun x y => ?_)
      change dx (u <| v ·) x y = (u x + v x) * (u y + v y) - (u x * u y + v x * v y)
      simp only [dx, v.leibniz, map_add, u.leibniz, smul_eq_mul]
      rw [← sub_eq_zero]
      exact (by ring : _ = -2 * (u x * v y + v x * u y)).trans (by simp [two_eq_zero])⟩,
    fun r u => jz k F <| by simp only [map_smul, jA]; exact jR (ia fun w =>
      show r * u _ * (r * u _) = r ^ 2 * (u _ * u _) by ring)⟩, fun d => jA k F (hF d)⟩
/-- Frobenius-Cartier. -/
noncomputable def frobeniusCartierSq : Derivation k F F →ₛₗ[frobenius F 2] Dual F
  (ImperfectionModule k F 2) := Classical.choose (exQ k F)
/-- Char-`2` dichotomy. -/
theorem degreeOne_hasseSchmidt_dichotomy_charTwo (D : Derivation k F F) :
    let d₁ : ⨁ n : ℕ, HH k F n := of (HH k F) 1 (derivationEquivHHOne k F D)
    d₁ ^ 2 = of (HH k F) 2 (wittEmbed k F 2 (frobeniusCartierSq k F D)) ∧
    (d₁ ^ 2 = 0 ↔ frobeniusCartierSq k F D = 0) ∧
    (frobeniusCartierSq k F D = 0 ↔ HasOrderTwoHasseSchmidt D) ∧
    (d₁ ^ 2 ≠ 0 → ¬ IsNilpotent d₁) := by
  let _ := Fact.mk Nat.prime_two; intro d1; let q := frobeniusCartierSq k F D
  have hs : d1 ^ 2 = of (HH k F) 2 (wittEmbed k F 2 q) := (kz k F).injective <| by
    rw [sq, map_mul, ko, ko,
      derivationEquivHHOne, trans_apply, apply_symm_apply, of_mul_of, wittEmbed,
      LinearMap.comp_apply, coe_toLinearMap, apply_symm_apply,
      show q = Classical.choose (exQ k F) D from rfl, h7 (exQ k F)]
    rfl
  obtain ⟨inj, nn⟩ := kX k F 2
  have h0 : d1 ^ 2 = 0 ↔ q = 0 :=
    ⟨fun h => inj (by simpa using congr($(hs.symm.trans h) 2)), fun h => by simp [hs, h]⟩
  refine ⟨hs, h0, ⟨fun hg => ?_, fun ⟨E, _, hm⟩ => jz k F <|
    (h7 (exQ k F) D).trans <| (show barHHMk _ _ = 0 from
      (mk_eq_zero _).mpr <| ke E fun x y => show dx E x y = D x * D y by
        rw [dx, hm, sub_eq_add]; exact (by ring : _ = 2 * (x * E y + y * E x) +
          D x * D y).trans (by simp [two_eq_zero])).trans (map_zero _).symm⟩,
    fun h ⟨m, e⟩ =>
    nn _ (mt h0.mpr h) ⟨m, by rw [← hs, ← pow_mul, mul_comm, pow_mul, e, zero_pow two_ne_zero]⟩⟩
  obtain ⟨E, hE⟩ := j7 D; obtain ⟨d, hd⟩ := lf (gV k F hE) fun w => congr($(jz k F <|
    (jA k F hE).trans (h7 (exQ k F) D).symm) w).trans congr($hg w)
  exact ⟨⟨⟨fun x => E x - d x, fun _ _ => by simp [hE.1]; abel⟩, fun a _ => show E _ - d _ = _ by
      rw [smul_def, smul_def, hE.2, d.leibniz, ← hd]; simp [gV]; ring⟩,
    by simp [show E 1 = 0 by simpa using hE.2 1 1], fun _ _ => by simp [hE.2, d.leibniz]; ring⟩
end
private lemma lY {R K : Type u} [CommRing R] [Field K] [CharP K 2] [Algebra R K] [a : Algebra K K]
    (h2 : ∀ c, algebraMap K K c = (c ^ 2) ^ 2) {s : K} (d : Derivation R K K) (hs : d s = 1) :
    Nontrivial (HH K K 1) ∧
    (∀ D : @Derivation K K K _ _ _ a _ a.toModule, HasOrderTwoHasseSchmidt D) ∧
    (∀ x, (of (HH K K) 1 x) ^ 2 = 0) ∧ ¬ IsMacLaneSeparable K K ∧
    ∃ y, ¬ IsNilpotent (of (HH K K) 2 y) := by
  let _ := Fact.mk Nat.prime_two; have da := d.map_add; have dp := ip 2 d
  have dm x y : d (x * y) = x * d y + y * d x := by simp [d.leibniz]
  let _ := ZMod.algebra K 2; let _ := a.toModule
  let _ := IsScalarTower.of_algebraMap_eq' (R := ZMod 2) (S := K) (A := K) (elim ..)
  let az := kc (R := K)
  have ha (z : @Derivation K K K _ _ _ a Semiring.toModule a.toModule) : HasOrderTwoHasseSchmidt z
      := let ⟨E, ea, em⟩ := j7 z
    ⟨⟨⟨E, ea⟩, fun c _ => by simp [smul_def, h2, em, ip 2, sq (c ^ 2), az]⟩,
      by simpa [az] using em 1 1, em⟩
  have ns : ¬ IsMacLaneSeparable K K := fun h => one_ne_zero <| h 2 Nat.prime_two ![1, s]
    ![s ^ 2, 1] (fun x hx i => by
      have : x 1 = 0 := by simpa [map_add d, dm, dp, hs, map_zero d] using congrArg d hx
      fin_cases i <;> simp_all) (by simp [h2, az]) 1
  let e1 := derivationEquivHHOne K K; obtain ⟨A⟩ := exists_adaptedPBasis K K 2
  obtain ⟨r⟩ := not_isEmpty_iff.mp (mt (isMacLaneSeparable_iff_imperfection A).1.mpr ns)
  exact ⟨⟨⟨e1 (iC d da dm fun c => (congrArg d (h2 c)).trans (dp _)), 0,
    e1.map_ne_zero_iff.mpr fun h =>
      one_ne_zero (α := K) (by simpa [iC, hs] using congr($h s))⟩⟩, ha, fun x =>
    let ⟨_, h0, hH, _⟩ := degreeOne_hasseSchmidt_dichotomy_charTwo K K (e1.symm x)
    (congrArg (of _ 1 · ^ 2) (e1.apply_symm_apply x)).symm.trans (h0.mpr (hH.mpr (ha _))), ns, _,
    let ib := ic A; (kX K K 2).2 (ib.coord r)
      fun h => one_ne_zero (α := K) (by simpa using congr($h (ib r)))⟩
/-- Char-`2` contrast. -/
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
   ∃ y : @HH K K _ _ alg₂ 2, ¬ IsNilpotent (of (@HH K K _ _ alg₂) 2 y)) := by
 open Polynomial in
 let _ := Fact.mk Nat.prime_two; intro F2 K _ a1 a2
 let _ := ULift.ringEquiv.toMulEquiv.isDomain (ZMod 2); let g := algebraMap F2[X] K; let s := g X
 let d0 := @Derivation.mk F2 F2[X] K _ _ _ _ Algebra.toModule Algebra.toModule
  ((IsScalarTower.toAlgHom F2 F2[X] K).toLinearMap ∘ₗ derivative)
  ((congrArg g derivative_one).trans g.map_zero) fun a b => by
   rw [smul_def, smul_def]; exact show g (derivative _) = g a * g _ + g b * g _ by
    rw [derivative_mul, map_add, map_mul, map_mul]; ring
 let d := fractionRingDeriv d0; let M : Module F2 K := Algebra.toModule
 let u := @LinearMap.toAddHom _ _ _ _ _ _ _ _ _ M M (@Derivation.toLinearMap _ _ _ _ _ _ _ _ M d)
 have dm : ∀ x y, u.1 (x * y) = x * u.1 y + y * u.1 x := @Derivation.leibniz' _ _ _ _ _ _ _ _ M d
 have hs : u.1 s = 1 := (bm d0 X).trans ((congrArg g derivative_X).trans
  g.map_one)
 refine ⟨?_, @lY F2 K _ _ _ _ a2 (fun _ => rfl) s d hs⟩; let _ := ZMod.algebra K 2
 let _ := a1; let _ := a1.toModule
 let _ := IsScalarTower.of_algebraMap_eq' (R := ZMod 2) (S := K) (A := K) (elim ..)
 let D1 := @iC K K _ _ a1 u.1 u.2 dm fun x => (congrArg u.1 (sq x)).trans ((dm x x).trans (kc _))
 obtain ⟨_, h0, hH, hn⟩ := degreeOne_hasseSchmidt_dichotomy_charTwo K K D1
 have no : ¬ HasOrderTwoHasseSchmidt D1 := fun ⟨E, h1, hm⟩ => one_ne_zero (α := K) <| by
  have e : E (s ^ 2 * 1) = s ^ 2 * E 1 := E.map_smul' s 1
  simp [sq s, hm, show D1 s = 1 from hs, h1, kc] at e
 have hq := mt (hH.mp ∘ h0.mp) no; exact ⟨D1, no, hq, hn hq⟩
section
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F]
private lemma ci {r s} (f : BarCochain k F r) (g : BarCochain k F s) (v) :
  barCup f g v = f (v <| .castAdd s ·) * g (v <| .natAdd r ·) := rfl
private lemma ly {n} (c : F) : ∑ s : Perm (Fin n), (s.sign : ℤ) • (c * ∏ t,
    if s t = t then (1 : F) else 0) = c := by
  rw [sum_eq_single 1 (fun _ _ h => by
    obtain ⟨t, e⟩ := Classical.not_forall.mp (h <| Perm.ext ·)
    rw [prod_eq_zero (mem_univ t) (if_neg e), mul_zero, smul_zero]) (by simp)]; simp
private noncomputable def dh (a : ι) : (List ι →₀ F) →ₗ[F] List ι →₀ F := lmapDomain F F (a :: ·)
private noncomputable def d4 : List ι -> List ι -> List ι →₀ F
  | [], y => .single y 1 | x, [] => .single x 1
  | a :: x, c :: y => dh a (d4 x (c :: y)) + (-1 : ℤ) ^ (x.length + 1) • dh c (d4 (a :: x) y)
private noncomputable def cC : (List ι →₀ F) →ₗ[F] (List ι →₀ F) →ₗ[F] List ι →₀ F :=
 linearCombination F (linearCombination F <| d4 ·)
private lemma jD (z : List ι →₀ F) : cC (.single [] 1) z = z :=
  fC (g := .id) (by rintro (_ | _) <;> simp [cC, d4]) z
private lemma j9 (z : List ι →₀ F) : cC z (.single [] 1) = z :=
  fC (f := cC.flip (.single [] 1)) (g := .id) (by rintro (_ | _) <;> simp [cC, d4]) z
section
variable {b : Basis (Option ι) k F}
private noncomputable def cz {n} : NormChain b n →ₗ[F] List ι →₀ F := lmapDomain F F ofFn
private lemma hX {a c} (h : a = c) (z : NormChain b a) : cz (normChainCast b h z) = cz z := by
 cases h; simp [jV]
private lemma kl {n} (a) (z : NormChain b n) : cz (normCons b n a z) = dh a (cz z) :=
 fC (f := cz ∘ₗ normCons b n a) (g := dh a ∘ₗ cz)
  (fun _ => by simp [cz, dh, a7, ofFn_succ]) z
private lemma ja {r s} (x : NormChain b r) (y : NormChain b s) :
    cz (normShuf b r s x y) = cC (cz x) (cz y) := by
  let rec sh : ∀ {a c} (u : Fin a -> ι) (v : Fin c -> ι),
      cz (normShuf b a c (.single u 1) (.single v 1)) = d4 (ofFn u) (ofFn v)
    | 0, c, u, _ => by
      rw [elim u elim0, am, hX]; cases c <;> simp [cz, d4, ofFn_succ]
    | _ + 1, 0, _, v => by rw [elim v elim0]; simp [ay, cz, d4, ofFn_succ]
    | a + 1, c + 1, u, v => by
      have cs {t} (w : Fin (t + 1) -> ι) : normCons b t (w 0) (.single (tailTuple w) 1) =
          .single w 1 := (a7 ..).trans <|
        congrArg (Finsupp.single · 1) (cons_self_tail w)
      let tu := tailTuple u; let tv := tailTuple v
      have h := congrArg cz (cB b a c (u 0) (v 0) (.single tu 1) (.single tv 1))
      simp only [tu, tv, cs, map_add, map_zsmul, kl, hX, sh tu v, sh u tv] at h
      rwa [ofFn_succ (f := u), ofFn_succ (f := v), d4, List.length_ofFn, ← ofFn_succ (f := u),
        ← ofFn_succ (f := v)]
  exact fC (f := cz ∘ₗ normShuf b r s x) (g := cC (cz x) ∘ₗ cz) (fun v =>
    fC (f := cz ∘ₗ (normShuf b r s).flip (.single v 1)) (g := cC.flip (cz (.single v 1)) ∘ₗ cz)
      (fun u => (sh u v).trans (by simp [cz, cC])) x) y
end
section
variable (b : Basis (Option ι) k F)
private lemma an (_ : b none = 1) {a c} (h : a = c) {z : NormChain b a}
  (hz : z ∈ normCycles b a) : normChainCast b h z ∈ normCycles b c := by
 cases h; rwa [jV]
noncomputable def normExtChain : (n : ℕ) → (Fin n → F) → NormChain b n
  | 0, _ => .single elim0 1
  | m + 1, v => normChainCast b (Nat.add_comm 1 m)
      (normShuf b 1 m (normChainGen b 1 1 ![v 0]) (normExtChain m (tailTuple v)))
private noncomputable abbrev fr := @normExtChain
private abbrev ky := @an
private lemma cx {m} (x : F) (v : Fin m -> F) : fr b (m + 1) (cons x v) =
  normChainCast b (Nat.add_comm 1 m) (normShuf b 1 m (ef b 1 1 ![x]) (fr b m v)) := rfl
private lemma ld : ∀ {n} (v : Fin n -> F),
    fr b n v = ∑ s : Perm (Fin n), (s.sign : ℤ) • ef b n 1 (v ∘ s)
  | 0, _ => gD fun u => by classical simp [fr, normExtChain, ef, normChainGen,
      jp, univ_unique, elim (default : Perm (Fin 0)) 1, elim u elim0]
  | m + 1, v => mapDomain_injective List.ofFn_injective <| show cz _ = cz _ by
    classical
    let lE x : (List ι →₀ F) →ₗ[F] _ := (normProj b x).sum fun i c => algebraMap k F c • dh i
    let fl (L : List F) : List ι →₀ F := L.foldr (lE · ·) (.single [] 1)
    let rec tg : ∀ {r} (w : Fin r -> F), cz (ef b r 1 w) = fl (ofFn w)
      | 0, _ => (congrArg cz (gD fun u => by
          simp [ef, normChainGen, jp, elim u elim0] : _ = .single elim0 1)).trans
          mapDomain_single
      | r + 1, w => by
        let tw := tailTuple w; have ec : ef b (r + 1) 1 w = (normProj b (w 0)).sum fun i c =>
            algebraMap k F c • normCons b r i (ef b r 1 tw) := gD fun u => by
          have nc i z : normCons b r i z u = if u 0 = i then z (tailTuple u) else 0 := (fC (f :=
            lapply u ∘ₗ normCons b r i) (g := if u 0 = i then lapply (tailTuple u) else 0) (fun _ =>
            by
                by_cases e : u 0 = i <;> simp [e, a7, single_apply, funext_iff,
                  forall_fin_succ, tailTuple]) z).trans (by split_ifs <;> rfl)
          by_cases h : normProj b (w 0) (u 0) = 0 <;> simp [Finsupp.sum, finsetSum_apply,
            Finsupp.smul_apply, nc, h, ef, normChainGen, jp, prod_univ_succ, smul_def,
            tw, tailTuple]
        rw [ec, ofFn_succ]; change _ = lE (w 0) (fl (ofFn tw)); rw [← tg tw]
        simp [lE, Finsupp.sum, kl]
    have s0 (i j : ι) z : cC (dh i (.single [] (1 : F))) (dh j z) =
        dh i (dh j z) - dh j (cC (dh i (.single [] 1)) z) :=
      fC (f := cC _ ∘ₗ dh j) (g := dh i ∘ₗ dh j - dh j ∘ₗ cC _)
        (fun _ => by simp [dh, cC, d4, sub_eq_add_neg]) z
    have s1 (x y : F) z : cC (fl [x]) (lE y z) = lE x (lE y z) - lE y (cC (fl [x]) z) := by
      change cC (lE x (.single [] (1 : F))) (lE y z) =
        lE x (lE y z) - lE y (cC (lE x (.single [] 1)) z)
      simp only [lE, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        smul_sum, s0, smul_sub, sum_sub_distrib]
      exact congrArg (_ - ·) (Finset.sum_comm.trans
        (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm ..))
    let rec sh x : ∀ {r} (w : Fin r -> F), cC (fl [x]) (fl (ofFn w)) =
        ∑ p : Fin (r + 1), (-1 : ℤ) ^ p.1 • fl (ofFn (p.insertNth x w))
      | 0, _ => by simp [fl, j9, ofFn_succ]
      | r + 1, w => by
        rw [ofFn_succ (f := w)]; change cC (fl [x]) (lE (w 0) (fl _)) = _
        rw [s1, sh, map_sum, sub_eq_add_neg, ← sum_neg_distrib]; conv_rhs => rw [sum_univ_succ]
        exact congrArg₂ (· + ·) (by simp [fl, ofFn_succ, insertNth_zero']) <| sum_congr rfl
          fun p _ => by
            let fn := Fin.cons (α := fun _ => F) (w 0) (p.insertNth x (tailTuple w))
            have e : p.succ.insertNth x w = fn := by
              conv_lhs => rw [← cons_self_tail w]
              exact insertNth_succ_cons ..
            rw [map_zsmul, congrArg (fl <| ofFn ·) e, ofFn_succ (f := fn), val_succ, pow_succ,
              mul_neg_one, neg_zsmul]; rfl
    let e := Equiv.ofBijective (fun q : Perm (Fin m) × Fin (m + 1) => Perm.decomposeFin.symm (0,
      q.1) *
      q.2.cycleRange) <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨a, p⟩ ⟨_, q⟩ h => by
        obtain rfl : q = p := p.cycleRange.injective <| (Perm.decomposeFin.symm (0, a)).injective
          (by simpa using congr($h q))
        exact Prod.ext (by dsimp at h; simpa using mul_right_cancel h) rfl,
        by simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]⟩
    simp only [fr, normExtChain, hX, ja, ld (tailTuple v), map_sum, map_zsmul, tg,
      show ofFn (n := 1) ![v 0] = [v 0] from rfl, sh, smul_sum, ← e.sum_comp, sum_prod_type]
    exact sum_congr rfl fun (a : Perm _) _ => sum_congr rfl fun p _ =>
      (mul_smul (a.sign : ℤ) ((-1 : ℤ) ^ p.1) _).symm.trans <|
      congrArg₂ (fun c w => c • fl (ofFn w))
        (by simp [e, Perm.decomposeFin.symm_sign, sign_cycleRange])
        (funext <| p.forall_iff_succAbove.mpr ⟨by simp [e], fun _ => by simp [e, tailTuple]⟩)
private lemma au (hb : b none = 1) {n} {f : BarCochain k F n}
  (hf : IsNormCochain k F n f) (v) : normPair b n f (fr b n v) = ∑ s : Perm _,
   (s.sign : ℤ) • f (v ∘ s) := by simp [ld, j3 b hb hf]
private lemma kv (hb : b none = 1) {r s} {x : NormChain b r} {y : NormChain b s} (hx : x ∈
    normCycles b r) (hy : y ∈ normCycles b s) : normShuf b r s x y ∈ normCycles b (r + s) := by
  have he {t} {z} (h : z ∈ normCycles b t) : normDiffExt b t z = 0 := by
    cases t; exacts [rfl, (aL b hb ..).trans h]
  have hz : ∀ n z, (∀ p : 0 < n, normDiff b _ (normChainCast b (Nat.sub_add_cancel p).symm z) = 0) →
      z ∈ normCycles b n
    | 0, _, _ => mem_top
    | m + 1, _, h => show normDiff b m _ = 0 by simpa [jV] using h m.succ_pos
  exact hz _ _ fun p => by simpa [he hx, he hy, dite_eq_ite] using normDiff_normShuf b hb r s x y p
private lemma kb (hb : b none = 1) : ∀ n v, fr b n v ∈ normCycles b n
  | 0, _ => mem_top
  | _ + 1, _ => ky b hb _
      (kv b hb (show normDiff b 0 _ = 0 by rw [be b hb]; rfl) (kb hb _ _))
private lemma aU (hb : b none = 1) (n) :
  range (normDiff b n) ≤ normCycles b n := fun _ ⟨w, e⟩ => by
 subst e; cases n; exacts [mem_top, congr($(cl b hb _) w)]
private lemma aJ (m) : normDivPow b 0 (m + 1) = 0 := by
 simp [normDivPow, normDivPowList]
private lemma ba (_ : b none = 1) (n) (c : BarHH k F n) :
    ∃ f : barCocycles k F n, IsNormCochain k F n f.1 ∧ j1 f = c :=
  Quotient.inductionOn' c fun g => let ⟨f, hc, hn, h⟩ :=
    (barHH_normalized_rep_and_exact k F).1 n g.1 g.2
    ⟨⟨f, hc⟩, hn, (Submodule.Quotient.eq _).mpr (by simpa [neg_sub] using neg_mem h)⟩
end
private lemma k2 {m} (h : BarCochain k F m) (v : Fin (m + 1) -> F) :
    (iH k F m h).alternatization v = 0 := by
  simp only [alternatization_apply, MultilinearMap.domDomCongr_apply, i4,
    Units.smul_def, zsmul_add, jb, smul_sum]
  rw [show (∑ s : Perm _, ∑ j, (s.sign : ℤ) • (-1 : ℤ) ^ (j.1 + 1) •
      h (contractTuple j (v <| s ·))) = 0 from sum_comm.trans <| sum_eq_zero fun j _ => by
    have ne : j.castSucc ≠ j.succ := castSucc_lt_succ.ne
    exact let q := swap j.castSucc j.succ; sum_involution (fun s _ => s * q) (fun s _ => by
      rw [show contractTuple j (v <| (s * _) ·) = contractTuple j (v <| s ·) from
          funext fun _ => by
        have sw {t : Fin (m + 1)} (a : t.1 ≠ j.1) (b : t.1 ≠ j.1 + 1) :
            v (s (q t)) = v (s t) := congrArg (v ∘ s)
          (Equiv.swap_apply_of_ne_of_ne (ne_of_val_ne a) (ne_of_val_ne b))
        dsimp only [contractTuple]; split_ifs
        exacts [sw (by simp; omega) (by simp; omega), by simp [q, mul_comm],
          sw (by dsimp; omega) (by dsimp; omega)], map_mul, Perm.sign_swap ne]
      simp) (fun _ _ _ e => ne.symm <| by simpa [q] using congr($e j.castSucc))
      (fun _ _ => mem_univ _) (by simp [q]), add_zero, add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
  exact sum_equiv (.mulRight (finRotate (m + 1))) _ _ fun s => by
    rw [Equiv.coe_mulRight, show initTuple (v <| (s * _) ·) = tailTuple (v ∘ s) from
        funext fun _ => by simp [initTuple, tailTuple], show (s * _) (.last m) = s 0 by simp,
      map_mul, sign_finRotate, Nat.add_sub_cancel]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_smul,
      smul_smul ((-1 : ℤ) ^ m), ← pow_add (-1 : ℤ),
      Odd.neg_one_pow (n := m + (m + 1)) ⟨m, by omega⟩]; simp; rfl
lemma bcL {n} (f : BarCochain k F n) (hf : f ∈ barCocycles k F n) (v : Fin n → F) (i : Fin n) (x y :
    F) : f.alternatization (update v i (x * y)) = x * f.alternatization (update v i y) + y *
    f.alternatization (update v i x) := by
  nontriviality F
  obtain ⟨_, b, hb⟩ := exists_normBasis k F; rcases n with _ | m; · exact i.elim0
  obtain ⟨g, hC, hN, h, eh⟩ := (barHH_normalized_rep_and_exact k F).1 (m + 1) f hf
  let t := swap (0 : Fin (m + 1)) i; let u := tailTuple (v ∘ t)
  have sw z : f.alternatization (update v i z) =
      (t.sign : ℤ) • normPair b _ g (fr b _ (cons z u)) := by
    have fg w : f.alternatization w = normPair b _ g (fr b _ w) :=
      (sub_eq_zero.mp <| by rw [← AlternatingMap.sub_apply, ← map_sub, ← eh]; exact k2 h w).trans
        ((alternatization_apply ..).trans (au b hb hN w).symm)
    rw [← Units.smul_def, ← fg, ← AlternatingMap.map_perm]
    exact congrArg _ <| funext <| cases (by cases i using cases <;> simp [u, tailTuple, t,
      (succ_ne_zero _).symm]) fun j => if e : j.succ = i then by simp [← e, t]
      else by simp [u, tailTuple, t, e, Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero e]
  simp only [sw, mul_smul_comm, ← smul_add, cx]; refine congrArg (_ • ·) ?_
  have hw {q} (e : q = m + 1) z : normPair b _ g (normChainCast b e (normDiff b q z)) = 0 := by
    subst e; rw [jV, ← af b hb hN,
      show hochschildCoboundary k F _ g = 0 from hC]; simp [normPair, kZ]
  have h0 := hw (q := 2 + m - 1) (by omega) (normChainCast b (by omega)
    (normShuf b 2 m (ef b 2 1 ![x, y]) (fr b m u)))
  rw [normDiff_normShuf b hb 2 m _ _ (by omega)] at h0
  simp only [Nat.two_pos, ↓reduceDIte, show normDiffExt b m (fr b m u) = 0 by
      cases m; exacts [rfl, (aL b hb ..).trans (kb b hb _ u)], aL b hb,
    dite_eq_ite, map_zero, ite_self, smul_zero, add_zero, ax,
    b3 b hb, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h0
  exact eq_of_sub_eq_zero (by rw [← neg_eq_zero.mpr h0]; ring)
noncomputable def barCocycleToAltMultideriv (n : ℕ) (f : BarCochain k F n) (hf : f ∈ barCocycles k F
  n) : AltMultiderivation k F n := ⟨f.alternatization, bcL f hf⟩
noncomputable def barCocycleToAltForm {n : ℕ} (f : barCocycles k F n) : AltForm F Ω[F⁄k] n :=
  surjInv (altFormKaehlerToMultideriv_bijective k F n).2 (barCocycleToAltMultideriv n f.1 f.2)
private noncomputable abbrev jw := @barCocycleToAltForm
private lemma aE {n} (f : barCocycles k F n) (v : Fin n -> F) :
    jw f (D k F <| v ·) = ∑ σ : Perm (Fin n), (σ.sign : ℤ) • f.1 (v ∘ σ) :=
  (congrArg (·.1 v) (surjInv_eq (altFormKaehlerToMultideriv_bijective k F n).2 _)).trans
    (by simp only [barCocycleToAltMultideriv, alternatization_apply, Units.smul_def]; rfl)
private abbrev i7 := @aE
private lemma bf {n} {w : AltForm F Ω[F⁄k] n}
  (h : ∀ v : Fin n -> F, w (D k F <| v ·) = 0) : w = 0 :=
 (altFormKaehlerToMultideriv_bijective k F n).1
  ((altMultiderivEquiv k F n).injective <| en <| AlternatingMap.ext h)
private lemma kd {n} {a b : AltForm F Ω[F⁄k] n}
  (h : ∀ v : Fin n -> F, a (D k F <| v ·) = b (D k F <| v ·)) :
  a = b := sub_eq_zero.mp <| bf fun v => sub_eq_zero.mpr (h v)
section
variable (k F)
lemma bHA (n : ℕ) : let c : barCocycles k F n → _ := barCocycleToAltForm
  (∀ a b, c (a + b) = c a + c b) ∧ (∀ (r : F) a, c (r • a) = r • c a) ∧
  ∀ a ∈ (barCoboundaries k F n).comap (barCocycles k F n).subtype, c a = 0 :=
 ⟨fun _ _ => kd fun _ => by simp [i7, _root_.add_apply, jb],
  fun _ _ => kd fun _ => by simp [i7, mul_sum, zsmul_eq_mul, mul_left_comm],
  fun f hf => bf fun v => (i7 f v).trans <| by
   cases n; · simp [show f.1 = 0 by simpa [barCoboundaries] using hf]
   obtain ⟨h, e⟩ : f.1 ∈ barCoboundaries k F _ := hf
   simp [← e, iH, ← k2 h v, alternatization_apply, Units.smul_def]; rfl⟩
/-- Degree-`n` HKR map. -/
noncomputable def barHHToAltForm (n : ℕ) : BarHH k F n →ₗ[F] AltForm F Ω[F⁄k] n :=
 liftQ _ ⟨⟨barCocycleToAltForm, (bHA k F n).1⟩, (bHA k F n).2.1⟩ (bHA k F n).2.2
lemma hAA : let L := lmap (barHHToAltForm k F); (L 1 = 1 ∧ ∀ x y, L (x * y) = L x * L y) ∧ ∀ c : F,
    L (algebraMap F _ c) = algebraMap F _ c := by
  have h1 : lmap (barHHToAltForm k F) 1 = 1 := (lmap_of _ 0 _).trans <| congrArg (of _ 0) <| kd
    fun v => (i7 ⟨barConst k F 1, _⟩ v).trans
      (by simp [barConst, univ_unique, elim (default : Perm (Fin 0)) 1]; rfl)
  refine ⟨⟨h1, fun x y => DirectSum.induction_on x (by simp) (fun r a => DirectSum.induction_on y
    (by simp) (fun s b => ?_) (by simp +contextual [mul_add])) (by simp +contextual [add_mul])⟩,
    fun _ => by simp [Algebra.algebraMap_eq_smul_one, h1]⟩
  refine Quotient.inductionOn₂' a b fun f g => ?_
  obtain ⟨e, he⟩ := bG r s
  simp only [of_mul_of, lmap_of]; refine congrArg (of (AltForm F _) _) <| kd fun _ =>
    show jw ⟨barCup f.1 g.1, _⟩ _ =
        ∑ q ∈ shuffleFinset r s, (q.sign : ℤ) • (jw f _ * jw g _) by
      simp only [comp_def, i7, ci, sum_mul_sum, smul_sum, ← sum_coe_sort (shuffleFinset r s),
        ← e.sum_comp, sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        simp only [he, map_mul, c3, Perm.mul_apply, bb, bC,
          Units.val_mul, zsmul_eq_mul, Int.cast_mul]; ring
end
private noncomputable def iy : ∀ {m}, (Fin m -> Derivation k F F) -> BarCochain k F m
  | 0, _ => barConst k F 1 | m + 1, d => barCup (iy (d ∘ .castSucc)) (iV (d (.last m)))
private lemma hV : ∀ {m} (d : Fin m -> Derivation k F F),
    (iy d ∈ barCocycles k F m ∧ IsNormCochain k F m (iy d)) ∧ ∀ v, iy d v = ∏ t, d t (v t)
  | 0, _ => ⟨⟨barConst_mem_cocycles 1, fun _ i => i.elim0⟩, fun _ => rfl⟩
  | _ + 1, d => have ih := hV (d ∘ .castSucc)
    ⟨⟨barCup_cocycle ih.1.1 (dBC _), fun _ => addCases (fun j h => mul_eq_zero_of_left
      (ih.1.2 _ j h) _) fun i h => mul_eq_zero_of_right _ (show d _ _ = 0 by simp [elim 0 i, h])⟩,
      fun _ => by rw [iy, ci, ih.2, prod_univ_castSucc]; rfl⟩
end
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
/-- HKR algebra map. -/
noncomputable def hhToAltAlg : (⨁ n : ℕ, HH k F n) →ₐ[F] AltAlgebra F Ω[F⁄k] :=
 (AlgHom.ofLinearMap (lmap (barHHToAltForm k F)) (hAA k F).1.1 (hAA k F).1.2).comp
  (yonedaAlgebraEquivBarCohomology k F).toAlgHom
private theorem a6 (n) : Surjective (barHHToAltForm k F n) := fun w => by
  classical
  obtain ⟨J, hJ, sp, hli⟩ := exists_linearIndependent F (Set.range (D k F))
  let B : Basis J F _ := .mk hli (by simp [sp, span_range_derivation])
  choose f hx using fun j : J => hJ j.2; have hB j : D k F (f j) = B j := by simp [B, hx]
  let _ := linearOrderOfSTO (WellOrderingRel (α := J))
  let ac (v : Fin n -> F) := univ.biUnion fun t => (B.repr (D k F (v t))).support
  let sm (U : Finset J) : BarCochain k F n := ∑ S ∈ U.powersetCard n, if h : #S = n then w (B ∘
    S.orderEmbOfFin h) • iy fun t => (B.coord (S.orderEmbOfFin h t)).compDer (D k F) else 0
  have ex U w (hw : ac w ⊆ U) : sm (ac w) w = sm U w := by
    simpa [sm] using sum_subset (powersetCard_mono hw) fun S hS hn => by
      have hc := (mem_powersetCard.mp hS).2
      obtain ⟨j, hj, ha⟩ := not_subset.mp (hn <| mem_powersetCard.mpr ⟨·, hc⟩)
      obtain ⟨t, rfl⟩ := (S.range_orderEmbOfFin hc).symm ▸ mem_coe.mpr hj
      rw [dif_pos hc]; exact mul_eq_zero_of_right _ <| ((hV _).2 _).trans <| prod_eq_zero (mem_univ
        t) (notMem_support_iff.mp fun m => ha <| mem_biUnion.mpr ⟨t, mem_univ t, m⟩)
  have eS (S : Finset _) {u} (m : u ∈ S) := ex (S.biUnion ac) u (subset_biUnion_of_mem ac m)
  let fw : BarCochain k F n := ⟨fun v => sm (ac v) v, @fun d v i x y => by
      cases elim d _; let u := update v i; let S : Finset _ := {u (x + y), u x, u y}
      rw [eS S (by simp [S, u]), eS S (by simp [S, u]), eS S (by simp [S, u]),
        (sm _).map_update_add],
    @fun d v i c x => by
      cases elim d _; let S : Finset _ := {update v i (c • x), update v i x}
      rw [eS S (by simp [S]), eS S (by simp [S]), (sm _).map_update_smul]⟩
  have hc : fw ∈ barCocycles k F n := ia fun w => by
    let S := insert (tailTuple w) (insert (initTuple w) (univ.image (contractTuple · w)))
    change iH k F n fw w = 0; rw [← (congr($(sum_mem (S := barCocycles k F n) fun _ _ => by
      split_ifs; exacts [smul_mem _ _ (hV _).1.1, zero_mem _]) w) : iH k F n (sm (S.biUnion ac))
        w = 0)]; simp only [i4, fw, MultilinearMap.coe_mk,
      fun i => eS S (u := contractTuple i w) (by simp [S])]
    rw [eS S (by simp [S]), eS S (by simp [S])]
  refine ⟨barHHMk fw hc, (altFormToSeries_bijective B n).1 <| funext fun ⟨S, hS⟩ => ?_⟩
  change jw ⟨fw, hc⟩ (B <| S.orderEmbOfFin hS ·) = w (B ∘ S.orderEmbOfFin hS); simp_rw [← hB]
  refine (i7 ..).trans <| (sum_congr rfl fun s _ => congrArg ((s.sign : ℤ) • ·) ?_).trans
    (ly _); dsimp [fw]; rw [ex S _ (biUnion_subset.mpr fun _ _ => by simp [hB])]
  simp [sm, ← hS, powersetCard_self, (hV _).2, hB, single_apply]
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
/-- Cycle `theta_{S, m}`. -/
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
private lemma lF (hb : b none = 1) (L : _ →ₗ[F] F) (r) : normDiff b 1 (cartierModCycle A b r) = 0 ∧
  normPair b 2 (eY b (gg L)) (cartierModCycle A b r) = L (ic A r).1 := by
 obtain ⟨hd, hp⟩ := k1 A b hb L r; have hw := jl b (gg L)
 rw [cartierModCycle]; split_ifs; swap; · exact ⟨hd, hp⟩
 simp [hd, hp, show ∀ v, normDiff b 1 (normExtChain b 2 v) = 0 from kb b hb 2,
  show ∀ u v, normPair b 2 (eY b (gg L)) (normExtChain b 2 ![u, v]) = 0 from fun u v => by
   rw [au b hb (hw.2.2 hb),
   ← Perm.decomposeFin.symm.sum_comp, sum_prod_type, sum_univ_two, Fintype.sum_unique,
   Fintype.sum_unique]
   simp [elim (default : Perm (Fin 1)) 1, gX (![u, v] ∘ _), hw.2.1 u v]]
private lemma bN (hb : b none = 1) (m : A.I₁ →₀ ℕ) :
    ∀ L, cartierDivProdList A b m L ∈ normCycles b (2 * (L.map m).sum)
  | [] => (mem_top : _ ∈ normCycles b 0)
  | r :: L => ky b hb _ (kv b hb
      ((normDivPow_cycle b hb _).2 (lF A b hb 0 r).1 _) (bN hb m L))
lemma thetaCycle_mem_cycles (hb : b none = 1) (n : ℕ) (q : ExtPolyIdx A.J A.I₁ n) :
  thetaCycle A b n q ∈ normCycles b n := ky b hb _
 (kv b hb (kb b hb _ _) (bN A b hb q.1.2 _))
/-- Class `[theta_{S, m}]`. -/
noncomputable def thetaClass (hb : b none = 1) (n : ℕ) (q : ExtPolyIdx A.J A.I₁ n) : NormHH b n :=
 Submodule.Quotient.mk ⟨thetaCycle A b n q, thetaCycle_mem_cycles A b hb n q⟩
/-- Independence of `theta`. -/
theorem thetaClass_linearIndependent (hb : b none = 1) (n : ℕ) :
    LinearIndependent F (thetaClass A b hb n) := gM fun T c hT q1 h1 => jg fun hq => by
  classical
  let _ := linearOrderOfSTO (WellOrderingRel (α := A.I₁))
  let ib := ic A; choose Lr hL using fun r => (ib.coord r).exists_extend
  let w r := eY b (gg (Lr r)); have hw r := jl b (gg (Lr r))
  let lp {m} (f : BarCochain k F m) : (List ι →₀ F) →ₗ[F] F := linearCombination F fun l =>
    if h : l.length = m then f fun t => b (some (l[t.1]'(h ▸ t.2))) else 0
  let d r : (List ι →₀ F) →ₗ[F] List ι →₀ F := linearCombination F fun
    | a :: c :: l => w r ![b (some a), b (some c)] • .single l 1 | _ => 0
  have cnS r a c z : d r (dh a (dh c z)) = w r ![b (some a), b (some c)] • z := fC
    (f := d r ∘ₗ dh a ∘ₗ dh c) (g := w r ![_, _] • .id) (fun _ => by simp [dh, d]) z
  have ds r x y : d r (cC x y) = cC (d r x) y + cC x (d r y) := by
    refine fC (f := d r ∘ₗ cC x) (g := cC (d r x) + cC x ∘ₗ d r) (fun q =>
      let sq : List ι →₀ F := .single q 1
      fC (f := d r ∘ₗ cC.flip sq) (g := cC.flip sq ∘ₗ d r + cC.flip (d r sq)) (fun p => ?_) x) y
    simp only [sq, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply]
    rcases p with _ | ⟨a, p⟩; · simp [jD, d]
    rcases q with _ | ⟨c, q⟩; · simp [j9, d]
    let uv := w r ![b (some a), b (some c)]
    have hL : d r (dh a (d4 p (c :: q))) = (-1 : ℤ) ^ p.length • uv • d4 p q +
        cC (d r (.single (a :: p) 1)) (.single (c :: q) 1) := by
      cases p; · cases q <;> simp [d4, dh, d, uv]
      simp only [d4, List.length_cons, map_add, map_zsmul, cnS]
      simp [d, cC, uv, smul_comm ((-1 : ℤ) ^ (_ + 1)), add_comm]
    have hR : d r (dh c (d4 (a :: p) q)) = uv • d4 p q +
        (-1 : ℤ) ^ (p.length + 1) • cC (.single (a :: p) 1) (d r (.single (c :: q) 1)) := by
      have sy : w r ![b (some c), b (some a)] = uv := (hw r).2.1 ..
      cases q; · cases p <;> simp [d4, dh, d, sy]
      simp only [d4, map_add, map_zsmul, cnS]; simp [d, cC, sy]
    simp only [cC, linearCombination_single, one_smul, d4, map_add, map_zsmul, hL, hR,
      zsmul_add, smul_smul]
    rw [← pow_add (-1 : ℤ), Even.neg_one_pow ⟨p.length + 1, rfl⟩, one_zsmul, pow_succ]; simp; abel
  let rec dpZ (z : NormChain b 2) : ∀ L, cz (normDivPowList b z L 0) = .single [] 1
    | [] => mapDomain_single
    | _ :: L => by
      rw [normDivPowList, sum_univ_one]; simp only [val_zero, pow_zero, one_smul, Nat.sub_zero,
        singleDivPow, hX, ja, dpZ z L, j9]; exact mapDomain_single
  let dp r a := cz (normDivPow b (cartierModCycle A b r) a)
  have d0 r : dp r 0 = .single [] 1 := dpZ _ _
  have z0 r : d r (.single [] 1) = 0 := by simp [d]
  have dD r s a : d r (dp s (a + 1)) = if s = r then dp s a else 0 := by
    let z := cartierModCycle A b s; let pl := normDivPowList b z
    let uw (v : Fin 2 → ι) := w r ![b (some (v 0)), b (some (v 1))]; let f v := z v * uw v
    let rec lr : ∀ L m, d r (cz (pl L (m + 1))) = (L.map f).sum • cz (pl L m)
      | [], _ => by simp [pl, normDivPowList]
      | v :: L, m => by
        let sp := singleDivPow b (v 0) (v 1)
        simp only [pl, normDivPowList, map_sum, map_smul, hX, ja, ds, smul_add, jb,
          List.map_cons, List.sum_cons, add_smul, smul_sum]
        refine congrArg₂ (· + ·) ((sum_univ_succ _).trans ?_) ((sum_univ_castSucc _).trans ?_)
        · rw [val_zero, show d r (cz _) = 0 by simpa [singleDivPow, cz] using z0 r, map_zero,
            LinearMap.zero_apply, smul_zero, zero_add]
          exact sum_congr rfl fun j _ => by
            rw [val_succ, show d r (cz (sp (j.1 + 1))) = uw v • cz (sp j.1) by
                rw [show sp _ = normCons b _ _ (normCons b _ _ _) from rfl, kl, kl]; exact cnS ..,
              Nat.succ_sub_succ, pow_succ', map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
            exact congrArg (· • _) (by dsimp [f]; ring)
        · rw [val_last, Nat.sub_self, dpZ, z0, map_zero, smul_zero, add_zero]
          exact sum_congr rfl fun i _ => by rw [val_castSucc, show m + 1 - i.1 = m - i.1 + 1 by
            omega, lr L, map_smul, smul_comm (z v ^ i.1)]
    let _ := linearOrderOfSTO (WellOrderingRel (α := Fin 2 → ι))
    have h1 : d r (dp s (a + 1)) = normPair b 2 (w r) z • dp s a := by
      simpa only [dp, normDivPow, ((z.support.sort_perm_toList _).map f).sum_eq, sum_map_toList, f,
        uw, normPair, kZ, Finsupp.sum, smul_eq_mul,
        fun v : Fin 2 → ι => gX (b <| some <| v ·)] using lr (z.support.sort (· ≤ ·)) a
    rw [h1, (lF A b hb _ s).2, show Lr r (ib s).1 = _ from congr($(hL r) _)]
    by_cases e : s = r <;> simp [e]
  let cL (m : A.I₁ →₀ ℕ) (L : List A.I₁) := L.foldr (fun r => cC (dp r (m r))) (.single [] 1)
  have cK r (m : A.I₁ →₀ ℕ) L : r ∉ L → d r (cL m L) = 0 := by
    induction L with | nil => exact fun _ => z0 r | cons s L ih =>
      intro h; cases e : m s
      · simpa [cL, e, d0, jD] using ih (h ∘ .tail _)
      · change d r (cC (dp s (m s)) (cL m L)) = 0
        simp [e, ds, dD, show s ≠ r from (h <| · ▸ .head _), ih (h ∘ .tail _)]
  let T' := T.filter (c · ≠ 0); let U := T'.biUnion (·.1.2.support); let L0 := U.sort (· ≤ ·)
  obtain ⟨q0, h2, hM⟩ := T'.exists_max_image (L0.map ·.1.2) ⟨q1, mem_filter.mpr ⟨h1, hq⟩⟩
  let S0 := q0.1.1; let m0 := q0.1.2; let fS := iy (iW A <| S0.orderEmbOfFin rfl ·)
  let deg (M : List A.I₁) : ℕ := M.foldr (fun _ => (2 + ·)) #S0
  let cP : ∀ M, BarCochain k F (deg M) := List.rec fS fun r _ => barCup (w r)
  have prC r {m} (f : BarCochain k F m) z : lp (barCup (w r) f) z = lp f (d r z) :=
    fC (g := lp f ∘ₗ d r) (fun
      | [] => by simp [lp, d]; omega
      | [_] => by simp [lp, d, show 1 ≠ 2 + m by omega]
      | _ :: _ :: l => by
        simp only [LinearMap.comp_apply, lp, d, linearCombination_single, List.length_cons,
          map_smul, show l.length + 1 + 1 = 2 + m ↔ l.length = m by omega, smul_eq_mul, one_mul]
        split_ifs with h; swap; · simp
        subst h; exact (ci ..).trans <| congrArg₂ (· * ·) (congrArg (w r) (gX _)) <|
          congrArg f <| funext fun _ => congrArg (b ∘ some) <| by simp [natAdd, Nat.add_comm 2]) z
  have hR r M l : ∀ a {x y}, d r x = 0 → d r y = 0 → lp (cP (replicate l r ++ M))
      (cC x (cC (dp r a) y)) = if l ≤ a then lp (cP M) (cC x (cC (dp r (a - l)) y)) else 0 := by
    induction l with | zero => simp | succ l ih =>
      rintro (_ | a) _ _ hx hy <;> rw [List.replicate_succ, List.cons_append,
        show lp (cP (_ :: _)) _ = _ from prC r (cP _) _, ds, ds]
      · simp [hx, d0, z0, jD, hy]
      · simpa [hx, dD, hy] using ih a hx hy
  let fl (L : List A.I₁) := L.flatMap fun r => replicate (m0 r) r
  have eL L : L.Nodup → ∀ {x}, (∀ s, d s x = 0) → ∀ m, L.map m ≤ L.map m0 →
      lp (cP (fl L)) (cC x (cL m L)) = if L.map m = L.map m0 then lp fS x else 0 := by
    induction L with | nil => intro _ _ _ _; simp [fl, cP, cL, j9]; rfl | cons r L ih =>
      intro hn _ hx m hl; obtain ⟨hr, hL⟩ := List.nodup_cons.mp hn
      rw [show fl (r :: L) = _ from List.flatMap_cons, show cL m (r :: L) = cC _ _ from rfl,
        hR r _ _ _ (hx r) (cK r m L hr)]
      obtain h | eq := Nat.lt_or_eq_of_le (le_of_not_gt (not_lt_of_ge hl <| .rel ·))
      · simp [h.not_ge, h.ne]
      · simpa [eq, d0, jD] using ih hL hx m
          (le_of_not_gt fun u => not_lt_of_ge hl (by simp only [List.map_cons, eq]; exact .cons u))
  have su {q} (m : q ∈ T') : q.1.2.support ⊆ U := subset_biUnion_of_mem (·.1.2.support) m
  have hD : deg (fl L0) = n := by
    rw [show ∀ M, deg M = #S0 + 2 * M.length from fun M => by
      induction M; exacts [rfl, by simp [deg, *]; omega], List.length_flatMap,
      List.map_congr_left fun _ _ => List.length_replicate,
      ((U.sort_perm_toList _).map m0).sum_eq, sum_map_toList,
      ← sum_of_support_subset m0 (su h2) (fun _ a => a) fun _ _ => rfl, q0.2]
  obtain ⟨G, hG, eG⟩ : ∃ G, (G ∈ barCocycles k F n ∧ IsNormCochain k F n G) ∧
      lp G = lp (cP (fl L0)) := hD ▸ ⟨cP _, by
        induction fl L0 with | nil => exact (hV _).1 | cons r _ ih =>
          exact ⟨barCup_cocycle (hw r).1 ih.1, fun _ => addCases (fun j h => mul_eq_zero_of_left
            ((hw r).2.2 hb _ j h) _) fun j h => mul_eq_zero_of_right _ (ih.2 _ j h)⟩, rfl⟩
  let pQ := liftQ (normBoundaries b n) ((normPair b n G).comp (normCycles b n).subtype)
    fun _ ⟨_, e⟩ => show normPair b n G _ = 0 by
      rw [← e, ← af b hb hG.2, show iH k F n G = 0 from hG.1]
      simp [normPair, kZ]
  have prL {m} (f : BarCochain k F m) z : lp f (cz z) = normPair b m f z :=
    fC (f := lp f ∘ₗ cz) (fun _ => by simp [cz, lp, ak]) z
  have ev {q} (hq : q ∈ T') : pQ (thetaClass A b hb n q) = if q = q0 then 1 else 0 := by
    have tc M : cz (cartierDivProdList A b q.1.2 M) = cL q.1.2 M := by
      induction M with | nil => exact mapDomain_single | cons _ _ ih =>
        exact (hX _ _).trans ((ja ..).trans (congrArg (cC _) ih))
    have eq : L0.filter (q.1.2 · ≠ 0) = q.1.2.support.sort (· ≤ ·) :=
      ((List.perm_ext_iff_of_nodup ((sort_nodup ..).filter _) (sort_nodup ..)).mpr fun _ => by
        rw [List.mem_filter, mem_sort, mem_sort, decide_eq_true_eq, mem_support_iff]
        exact ⟨(·.2), fun h => ⟨su hq (mem_support_iff.mpr h), h⟩⟩).eq_of_pairwise'
        ((pairwise_sort ..).filter _) (pairwise_sort ..)
    have cf : cL q.1.2 (q.1.2.support.sort (· ≤ ·)) = cL q.1.2 L0 := eq ▸ by
      induction L0 with | nil => rfl | cons r _ ih =>
        by_cases e : q.1.2 r = 0 <;> simp [e, cL, d0, jD, ← ih]
    change normPair b n G (thetaCycle A b n q) = _
    rw [← prL, congr($eG _), thetaCycle, hX, ja, tc, cf, eL L0 (sort_nodup ..) (fun s => by
      generalize #q.1.1 = m, (fun t => A.sJ (q.1.1.orderEmbOfFin rfl t)) = v
      induction m with | zero => exact (congrArg (d s) mapDomain_single).trans (z0 s) | succ _ ih =>
        rw [normExtChain, show cz _ = _ from hX .., ja, ds, ih, map_zero, add_zero,
          show d s (cz _) = 0 from fC (f := d s ∘ₗ cz (b := b)) (g := 0)
            (fun _ => by simp [cz, d]) _]; simp)
      _ (hM q hq)]
    by_cases hm : L0.map q.1.2 = L0.map m0; swap
    · rw [if_neg hm, if_neg fun e : q = q0 => hm (e ▸ rfl)]
    have eM : q.1.2 = m0 := gD fun r => if hr : r ∈ U then
      List.map_eq_map_iff.mp hm r ((mem_sort _).mpr hr) else
      (notMem_support_iff.mp (hr <| su hq ·)).trans (notMem_support_iff.mp (hr <| su h2 ·)).symm
    have hc : #q.1.1 = #S0 := by
      have : #S0 + 2 * (m0.sum fun _ a => a) = n := q0.2
      have : #q.1.1 + 2 * (m0.sum fun _ a => a) = n := eM ▸ q.2; omega
    rw [if_pos hm, (by rintro _ _ rfl; rfl : ∀ d h (e : d = #S0),
      cz (fr b d (A.sJ <| q.1.1.orderEmbOfFin h ·)) = cz (fr b _
        (A.sJ ∘ q.1.1.orderEmbOfFin (h.trans e)))) _ rfl hc, prL,
      au b hb (hV _).1.2]
    split_ifs with e; · subst e; simpa [fS, (hV _).2, jT, S0] using ly (1 : F)
    obtain ⟨j, hj, hn⟩ := not_subset.mp fun s => e <| en <|
      Prod.ext (eq_of_subset_of_card_le s hc.le).symm eM
    obtain ⟨t, rfl⟩ := (S0.range_orderEmbOfFin rfl).symm ▸ mem_coe.mpr hj
    exact sum_eq_zero fun _ _ => smul_eq_zero_of_right _ <| ((hV _).2 _).trans <|
      prod_eq_zero (mem_univ t)
        (by rw [Function.comp_apply, Function.comp_apply, jT]
            exact if_neg fun h => hn (by rw [← h]; exact orderEmbOfFin_mem ..))
  have h0 : ∑ q ∈ T', c q • pQ (thetaClass A b hb n q) = 0 := by
    rw [sum_filter_of_ne (p := (c · ≠ 0)) fun _ _ h (z : c _ = 0) => h (by simp [z])]
    simpa using congrArg pQ hT
  exact (mem_filter.mp h2).2 <| by
    simpa [smul_ite, h2] using (sum_congr rfl fun _ m => congrArg (_ • ·) (ev m)).symm.trans h0
end
end
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Fact (Nat.Prime 2)] [CharP k 2]
  [CharP F 2]
/-- Cartier matrix of `A`. -/
noncomputable def frobeniusCartierMatrix (A : AdaptedPBasis k F 2) (r : A.I₁) : A.J →₀ F :=
 (b1M A r).sum fun a e => algebraMap k F (pMonom A.b₀ a.1) •
  mapRange (· ^ 2) (zero_pow two_ne_zero) ((adaptedKaehlerBasis A).repr (D k F e))
/-- Cartier matrix entries. -/
lemma frobeniusCartierMatrix_apply [Algebra (ZMod 2) k] [Algebra (ZMod 2) F] [IsScalarTower (ZMod 2)
    k F] (A : AdaptedPBasis k F 2) (r : A.I₁) (j : A.J) : frobeniusCartierMatrix A r j = ∑ α ∈
    (b₁Coeff A r).support, algebraMap k F (pMonom A.b₀ α.1) * (adaptedCoordDeriv A j (b₁Coeff A r
    α)) ^ 2 ∧ frobeniusCartierMatrix A r j = frobeniusCartierSq k F (adaptedCoordDeriv A j)
    (adaptedImperfBasis A r) := by
  refine (and_iff_left_of_imp (·.trans ?_)).mpr (by simp [frobeniusCartierMatrix, b₁Coeff,
    Finsupp.sum, bx, smul_def])
  obtain ⟨E, hE⟩ := j7 (iW A j); let Ea : F →+ F := .mk' E hE.1
  rw [show frobeniusCartierSq k F _ _ = gV k F hE (ic A r).1 from
    congr($(jz k F <| (h7 (exQ k F) _).trans (jA k F hE).symm) _)]
  simp only [adaptedImperfBasis, mk_apply, Finsupp.sum, map_sub, map_sum, map_smul,
    Basis.baseChange_apply, i3, A.kBasis_val, Sum.elim_inr,
    fun a => show gV k F hE (1 ⊗ₜ D _ k a) = E (algebraMap k F a) by simp [gV],
    smul_eq_mul, eq_sub_iff_add_eq, ← jb,
    show E _ = _ from (congrArg Ea (b7 A r)).trans (map_sum Ea ..)]
  exact sum_congr rfl fun a _ => show _ = E (_ ^ 2 * _) by
    rw [jG, hE.2, ip 2, sq (b₁Coeff A r a), hE.2, kc]
    simp [b₁Coeff, sq, add_comm]
end
end
section
open scoped Polynomial
open Finsupp Function Submodule IsScalarTower Finset Polynomial Algebra.TensorProduct
open Fin (elim0 last cases prod_univ_succ sum_univ_succ val_zero)
open LinearMap (ker range ker_eq_bot ext_ring toSpanSingleton flip_apply mulLeft)
open Module (Basis Finite)
open Quotient (ind)
open Subsingleton (elim)
open TensorProduct hiding lift
open TensorProduct (induction_on)
private abbrev cO:=@EnvelopingAlgebra
private abbrev dq:=@algebraMap
private abbrev hY:=@Algebra.algebraMap_eq_smul_one
private abbrev gU:=@Algebra.smul_def
private abbrev cS:=@map_smul
private abbrev e9:=@tmul_mul_tmul
private abbrev z4:=@congrArg
private abbrev fq:=@LinearMap.comp_apply
private abbrev fT:=@LinearMap.restrictScalars
private abbrev fo:=@Submodule.Quotient.eq
private abbrev gS:=@of_algebraMap_eq'
private abbrev fu:=@LinearMap.ext
private abbrev gy:=@Subtype.ext
private abbrev fE:=@Finsupp.ext
private abbrev ew:=@tailTuple
private abbrev dr:=@Fin.cons
private abbrev fx:=@AddSubmonoidClass.coe_finsetSum
private abbrev d9:=@linearCombination_single
private abbrev gZ:=@smul_single_one
private abbrev dK:=@congrArg₂
private abbrev f9:=@mapRange.linearMap_apply
private abbrev gC:=@mapDomain_apply_of_injective
private abbrev iz:=@Module.finrank_eq_card_basis
private noncomputable abbrev fB:=@linearCombination
private noncomputable abbrev gY:=@mapRange.linearMap
private noncomputable abbrev eV:=@normChainCast
private abbrev iJ:=@mapDomain_of_notMem_range
private abbrev ij:=@Algebra.coe_linearMap
private abbrev cj:=@map_zero
private abbrev c7:=@map_add
private abbrev dU:=@map_sub
private abbrev dS:=@map_sum
private abbrev dZ:=@map_mul
private abbrev el:=@one_smul
private abbrev eI:=@mapRange_apply
private noncomputable abbrev ca:=@single
private noncomputable abbrev dz:=@Module.finrank
private abbrev eW:=@one_mul
private abbrev eX:=@mul_one
private abbrev fv:=@mul_comm
private abbrev f7:=@LinearEquiv.coe_coe
private abbrev fm:=@LinearMap.codRestrict
private abbrev g6:=@Finsupp.smul_apply
private abbrev fU:=@sub_eq_zero
private abbrev ek:=@add_zero
private abbrev fL:=@map_neg
private abbrev gJ:=@finsetSum_apply
private abbrev gf:=@sub_eq_add_neg
private abbrev fO:=@mul_left_comm
private abbrev f8:=@sub_add_cancel
private abbrev gT:=@mul_assoc
private noncomputable abbrev fK:=@normProj
private noncomputable abbrev gx:=@lmapDomain
private noncomputable abbrev fZ:=@mapDomain
private structure FreeRes (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
 idx:ℕ->Type u
 d:∀n:ℕ,(idx (n+1)→₀R)→ₗ[R]idx n→₀R
 ε:(idx 0→₀R)→ₗ[R]M
 d_comp_d:∀n:ℕ,(d n).comp (d (n+1))=0
 ε_comp_d:ε.comp (d 0)=0
 ε_surj:Surjective ε
 exact_zero:∀x,ε x=0->∃y,d 0 y=x
 exact_succ:∀n x,d n x=0->∃y,d (n+1) y=x
private noncomputable def ad {R F α β : Type u} [CommRing R] [CommRing F] [Algebra R F]
 (f : (α →₀ R) →ₗ[R] β →₀ R) :(α→₀F)→ₗ[F] β→₀F:=
 fB F fun i=>(f (single i 1)).mapRange (dq R F) (map_zero _)
section
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
private noncomputable def FreeRes.bdry (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F]
 (n : ℕ) :(P.idx (n+1)→₀F)→ₗ[F]P.idx n→₀F:=ad (P.d n)
private noncomputable def FreeRes.cyc (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F] :
 (n:ℕ)->Submodule F (P.idx n→₀F) | 0=>⊤ | m+1=>ker (P.bdry F m)
private noncomputable def FreeRes.bdr (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F]
 (n : ℕ) :Submodule F (P.cyc F n):=(range (P.bdry F n)).comap (P.cyc F n).subtype
private noncomputable instance (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F] (n : ℕ) :
 AddCommGroup (P.cyc F n) := Submodule.addCommGroup _
private noncomputable instance (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F] (n : ℕ) :
 Module F (P.cyc F n) := Submodule.module _
private noncomputable abbrev FreeRes.hom (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F]
 (n : ℕ) :Type u:=@HasQuotient.Quotient _ _ Submodule.hasQuotient (P.bdr F n)
private noncomputable instance (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F] (n : ℕ) :
 AddCommGroup (P.hom F n) := Submodule.Quotient.addCommGroup _
private noncomputable instance (P : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F] (n : ℕ) :
 Module F (P.hom F n) := Submodule.Quotient.module _
end
private def c9 (idx : ℕ -> Type u) :ℕ->Type u | 0=>idx 0 | m+1=>idx (m+1)⊕idx m
private abbrev bM:=@DFunLike.congr_fun
section
variable (R F : Type u) [CommRing R] [CommRing F] [Algebra R F] {E A B D M N : Type u}
 {I : ℕ → Type u}
private noncomputable abbrev eu :(A→₀R)→ₗ[R]A→₀F:=gY (Algebra.linearMap R F)
variable {R F} [CommRing E] [Algebra F E] [Algebra R E] [IsScalarTower R F E] [AddCommGroup M]
 [Module R M] [AddCommGroup N] [Module R N]
private lemma cV :∀{f g:(A→₀R)→ₗ[R]M},(∀i,f (ca i 1)=g (ca i 1))->f=g:=fun h=>lhom_ext' fun i=>
 ext_ring (h i)
private lemma hh {S : Submodule R M} {x} :S.mkQ x=0↔x∈S:=Quotient.mk_eq_zero S
private lemma ft :∀(f:(A→₀R)→ₗ[R]B→₀_),
 fT R (ad f)∘ₗeu R F=eu R F∘ₗf:=fun _=>cV fun _=>by simp[ad];rfl
private lemma d3 :∀(g:(B→₀R)→ₗ[R]D→₀_) (f:(A→₀_)→ₗ[_]_),
 ad (F:=F) (g∘ₗf)=ad g∘ₗad f:=fun g _=>cV fun _=>by
  simpa[ad,ij]using(bM (ft g) _).symm
private lemma hU :∀f g:(A→₀_)→ₗ[R]B→₀_,ad (F:=F) (f+g)=ad f+ad g:=fun _ _=>
 cV fun _=>by simp[ad,mapRange_add]
private lemma f1 :∀r (f:(A→₀R)→ₗ[R]B→₀_),ad (F:=F) (r•f)=dq R F r•ad f:=
 fun _ _=>cV fun _=>by ext;simp[ad,gU]
private lemma g7 :ad (F:=F) (.id:(A→₀R)→ₗ[R]_)= .id:=cV fun _=>by simp[ad]
private lemma jP :ad (F:=F) (0:(A→₀R)→ₗ[R]B→₀R)=0:=cV fun _=>by simp[ad]
private lemma gi :∀(f:(A→₀R)→ₗ[R]B→₀_),
 ad (ad (F:=F) f)=ad (F:=E) f:=fun _=>cV fun _=>by
  ext;simp[ad,<-algebraMap_apply R F E]
private noncomputable def hW :∀[Zero A]{p:A->Prop}{q},(q->∃y,p y)->{a // q->p a}:=fun{_ _ q} h=>by
 classical exact if c:q then⟨_,fun _=>(h c).choose_spec⟩else⟨0,fun g=>(c g).elim⟩
private lemma ei :∀(P:FreeRes R M) n x,P.d n (P.d (n+1) x)=0:=fun P n=>bM (P.d_comp_d n)
private lemma fp :∀(P:FreeRes R M) x,P.ε (P.d 0 x)=0:=fun P=>bM P.ε_comp_d
private lemma jy :∀(P:FreeRes R M) n w,P.bdry F n w∈P.cyc F n:=fun P n w=>by
 cases n;exacts[trivial,bM (by rw[<-d3,P.d_comp_d];exact jP:ad _∘ₗad _=0) w]
private noncomputable def f6 :∀(P:FreeRes R M) (Q:FreeRes R N),(M→ₗ[R]N)->∀n,(P.idx
 n→₀R)→ₗ[R]Q.idx n→₀R
 | P,Q,u,0=>fB R fun i=>(Q.ε_surj (u (P.ε (ca i 1)))).choose
 | P,Q,u,1=>fB R fun i=>(hW (Q.exact_zero (f6 P Q u 0 (P.d 0 (ca i 1))))).1
 | P,Q,u,m+2=>fB R fun i=>(hW (Q.exact_succ m (f6 P Q u (m+1) (P.d _ (ca i 1))))).1
private lemma gk :∀(P:FreeRes R M) (Q:FreeRes R N) u,Q.ε∘ₗf6 P Q u 0=u∘ₗP.ε/\∀n,Q.d n∘ₗf6 P Q u
 (n+1)=f6 P Q u n∘ₗP.d n:=fun P Q u=>by
 have e:Q.ε∘ₗf6 P Q u 0=u∘ₗP.ε:=cV fun _=>by simpa[f6]using(Q.ε_surj _).choose_spec
 refine⟨e,fun n=>Nat.rec (cV fun _=>by
  simpa[f6]using(hW (Q.exact_zero _)).2 ((bM e _).trans<|by simp[fp P])) (fun m h=>cV fun _=>
  by simpa[f6]using(hW (Q.exact_succ m _)).2 ((bM h _).trans<|by simp[ei P])) n⟩
private noncomputable def ga (P : FreeRes R M) (h : ∀ n, (P.idx n →₀ R) →ₗ[R] P.idx n →₀ R) :
 ∀n,(P.idx n→₀R)→ₗ[R]P.idx (n+1)→₀R
 | 0=>fB R fun i=>(hW (P.exact_zero ((h 0- .id) (ca i 1)))).1
 | m+1=>fB R fun i=>(hW (P.exact_succ m ((h (m+1)- .id-ga P h m∘ₗP.d m) (ca i 1)))).1
private noncomputable def fX :∀(P:FreeRes R M) (Q:FreeRes R N){f:∀n,(P.idx n→₀R)→ₗ[R]_},(∀n,Q.d
 n∘ₗf (n+1)=f n∘ₗP.d n)->∀n,P.hom F n→ₗ[F]Q.hom F n:=fun P Q {f} u n=>
 have c k:Q.bdry F k∘ₗad (f (k+1))=ad (f k)∘ₗP.bdry F k:=by simp only[FreeRes.bdry,<-d3,u]
 mapQ _ _ (fm _ (ad (f n)∘ₗ(P.cyc F n).subtype) fun z=>by
  cases n;exacts[trivial,(bM (c _) z.1).trans<|(z4 (ad (f _)) (z.2:P.bdry F _ z.1=0)).trans
   (cj _)])
  fun _ ⟨w,e⟩=>⟨_,(bM (c n) w).trans (z4 (ad (f n)) e)⟩
private lemma iG :∀(P:FreeRes R M) (Q:FreeRes R N){f:∀n,(P.idx n→₀R)→ₗ[R]_}{g:∀n,(Q.idx n→₀
 R)→ₗ[R]_} (u:∀n,Q.d n∘ₗf (n+1)=f n∘ₗP.d n) (v:∀n,P.d n∘ₗg (n+1)=g n∘ₗQ.d n),P.ε∘ₗg 0∘ₗf 0=P.ε->∀n,
 fX (F:=F) Q P v n∘ₗfX P Q u n= .id:=fun P Q {f g} u v o n=>by
 let h k:=g k∘ₗf k;let s:=ga P h
 have B k x:P.d k (h (k+1) x)=h k (P.d k x):=(bM (v k) _).trans (z4 _ (bM (u k) x))
 have A:h 0- .id=P.d 0∘ₗs 0:=cV fun _=>by
  simpa[s,ga]using((hW (P.exact_zero _)).2 (by rw[dU,fU];exact bM o _)).symm
 have D k:h (k+1)- .id=P.d (k+1)∘ₗs (k+1)+s k∘ₗP.d k:=by
  have q m (e:∀i,P.d m (h _ (ca i 1)-ca i 1-s m (P.d m (ca i 1)))=0):h (m+1)- .id=P.d _∘ₗs _+s
   m∘ₗP.d m:=cV fun i=>eq_add_of_sub_eq (by
   simpa[s,ga]using((hW (P.exact_succ m _)).2 (e i)).symm)
  exact Nat.rec (q 0 fun _=>by rw[dU,dU,B 0];exact fU.mpr (bM A _)) (fun m E=>
   q _ fun _=>by rw[dU,dU,B];simpa[s,ga,ei P,sub_eq_iff_eq_add]using bM E (P.d _ (ca _ 1)))
    k
 refine fu fun c=>let⟨z,e⟩:=mkQ_surjective _ c;e▸(fo (P.bdr F n)).mpr ⟨ad (s n) z.1,?_⟩
 change(ad (P.d n)∘ₗad (s n)) z.1=ad (g n) (ad (f n) z.1)-z.1
 rw[<-d3,show ad (g n) (ad (f n) z.1)-z.1=ad (h n- .id) z.1 by
  let I:(P.idx n→₀R)→ₗ[R]_:=.id;rw[<-fq,<-d3];exact sub_eq_of_eq_add ((z4 (ad · z.1)
   (sub_add_cancel (h n) I).symm).trans (by rw[hU,LinearMap.add_apply,g7];rfl))]
 cases n; · rw[A]
 · simpa[hU,d3,show ad (P.d _) z.1=0 from z.2]using(bM (z4 ad (D _)) z.1).symm
private lemma iR :∀(b:Basis D R F) (f:(A→₀R)→ₗ[R]B→₀_) c x,gY (b.coord c) (ad f x)=f (gY
 (b.coord c) x):=fun b f c x=>bM (lhom_ext fun i r=>by
  change gY _ (ad f _)=f (mapRange _ (cj _) _);rw[mapRange_single,<-gZ i r,cS (ad f),
   <-gZ i (b.coord c r),cS f];ext;simp[ad,fv r,<-gU,fv (b.repr r c)]:gY (b.coord c)∘ₗfT R
   (ad f)=f∘ₗ_) x
private lemma jo :∀(b:Basis D R F) (x:A→₀F),∃s:Finset D,∑c∈s,b c•eu R F (gY (b.coord c) x)=x:=
 fun b x=>by
 classical let _:=Classical.decEq D;refine⟨x.support.biUnion fun i=>(b.repr (x i)).support,fE fun
  i=> ?_⟩
 simp only[gJ,g6,f9,eI,Basis.coord_apply,ij,smul_eq_mul,fv (b _),<-gU];by_cases h:x i=0
 · simp[h]
 · rw[<-sum_subset (subset_biUnion_of_mem (fun j=>(b.repr (x j)).support) (mem_support_iff.mpr h))
   fun _ _=>by simp+contextual]
   simpa[linearCombination_apply,Finsupp.sum]using b.linearCombination_repr (x i)
private noncomputable def cg :(A⊕B→₀R)→ₗ[R]A→₀R:=lcomapDomain .inl Sum.inl_injective
private noncomputable def bl :(A⊕B→₀R)→ₗ[R]B→₀R:=lcomapDomain .inr Sum.inr_injective
private noncomputable def dd (a : A →₀ R) (b : B →₀ R):=fZ Sum.inl a+fZ Sum.inr b
private lemma dB :∀(a:A→₀R) (b:B→₀_),cg (dd a b)=a/\bl (dd a b)=b:=fun _ _=>
 ⟨by ext;simp[cg,dd,gC Sum.inl_injective,iJ],
  by ext;simp[bl,dd,gC Sum.inr_injective,iJ]⟩
private lemma gQ :∀{x y:A⊕B→₀R},cg x=cg y->bl x=bl y->x=y:=fun a b=>
 fE fun | .inl i=>bM a i | .inr j=>bM b j
private noncomputable def fe (f : (D →₀ R) →ₗ[R] A →₀ R) (g : (D →₀ R) →ₗ[R] B →₀ R):=
 gx R R Sum.inl∘ₗf-gx R R Sum.inr∘ₗg
private lemma gH :∀(f:(D→₀R)→ₗ[R]A→₀R) (g:_→ₗ[_]B→₀_) z,cg (fe f g z)=f z/\bl (fe f g z)= -g
 z:=fun f g z=>(show fe f g z=dd (f z) (-g z)by
  rw[fe,LinearMap.sub_apply,gf,fq,fq,<-fL (gx R R _)];rfl)▸dB ..
private lemma gO :((∀{A B},ad (F:=F) (cg:(A⊕B→₀R)→ₗ[R]_)=cg)/\ ∀{A B},ad (F:=F) (bl:(A⊕B→₀
 R)→ₗ[R]_)=bl)/\ ∀{A B D}(f:(D→₀R)→ₗ[R]A→₀_) (g:_→ₗ[_]B→₀_),ad (F:=F) (fe f g)=fe (ad f)
 (ad g):=
 ⟨⟨cV fun q=>by cases q <;> ext <;> simp[ad,cg],
   cV fun q=>by cases q <;> ext <;> simp[ad,bl]⟩,fun{A B D} _ _=>by
   have r {X}(h:X->A⊕B):ad (gx R R h)=gx F F h:=cV fun _=>by simp[ad]
   let _ : AddCommGroup ((D→₀R)→ₗ[R]A⊕B→₀R) := LinearMap.addCommGroup
   let _ : AddCommGroup ((D→₀F)→ₗ[F]A⊕B→₀F) := LinearMap.addCommGroup
   rw[fe,gf,hU,<-neg_one_smul R,f1,d3,d3,r,r];simp[fe,gf]⟩
private lemma gK :∀(g:(B→₀R)→ₗ[R]D→₀_),ad (F:=F) (g∘ₗ(bl:(A⊕_→₀_)→ₗ[_]_))=ad g∘ₗbl:=fun
 _=>(d3 ..).trans (z4 _ gO.1.2)
private noncomputable def iQ :(∀k,(I (k+1)→₀R)→ₗ[R]I k→₀R)-> (∀k,(I k→₀R)→ₗ[R]I k→₀R)->∀k,(c9
 I (k+1)→₀R)→ₗ[R]c9 I k→₀R
 | d,f,0=>d 0∘ₗcg+f 0∘ₗbl | d,f,k+1=>fe (d (k+1)∘ₗcg+f (k+1)∘ₗbl) (d k∘ₗbl)
private def gv (I : ℕ -> Type u) :ℕ->Type u | 0=>I 0 | n+1=>I (n+1)⊕gv I n
private noncomputable def e6 :∀n,(gv I n→₀R)→ₗ[R]I n→₀R | 0=> .id | _+1=>cg
private noncomputable def f4 :∀n,(I n→₀R)→ₗ[R]gv I n→₀R
 | 0=> .id | _+1=>gx R R .inl
private noncomputable def g2 (d : ∀ r, (I (r + 1) →₀ R) →ₗ[R] I r →₀ R)
 (s : ∀ r, (I r →₀ R) →ₗ[R] I (r + 1) →₀ R) :R->R->∀n,(gv I (n+1)→₀R)→ₗ[R]gv I n→₀R
 | a,_,0=>d 0∘ₗcg+a•bl
 | a,b,n+1=>fe (d (n+1)∘ₗcg+a•(cg∘ₗbl)+s n∘ₗe6 n∘ₗbl∘ₗbl)
  (g2 d s b a n∘ₗbl)
private noncomputable def kY :∀(P:FreeRes R M) (B:∀r,(P.idx r→₀R)→ₗ[R]_) (p:M→ₗ[R]N){x y t:R},x*y=
 t->(∀r,B (r+1)∘ₗB r=0)->(∀u,P.d 0 (B 0 u)=t•u)-> (∀r e,P.d (r+1) (B (r+1) e)+B r (P.d r e)=
 t•e)->Surjective p->(∀s,p s=0↔∃u,x•u=s)-> (∀s:M,x•s=0->∃u,y•u=s)->(∀s:M,y•s=0->∃u,x•u=s)->FreeRes R
 N:=fun P B p {x y t} W w f i A Y X K=>
 let v:=P.idx;let D:=g2 P.d B
 have E c d k z:cg (D c d (k+1) z)=P.d (k+1) (cg z)+c•cg (bl z)+B k (e6 k (bl (bl z)))/\ bl
  (D c d (k+1) z)= -D d c k (bl z):=gH _ _ z
 have T {k c d}(h:c*d=t) (e:v k→₀R):c•d•e=t•e:=(h▸mul_smul c d e).symm
 have V n:∀c d,c*d=t->D c d n∘ₗD c d (n+1)=0:=Nat.rec (fun c d h=>fu fun z=>show P.d 0 _+c•_=0 by
   rw[(E c d 0 z).1,(E c d 0 z).2];change _+c• -(P.d 0 _+d•(bl (bl z):v 0→₀R))=0;rw[c7,c7,ei
    P,zero_add,cS,f,smul_neg,smul_add,T h];exact add_neg_cancel _)
  (fun m O c d h=>fu fun z=>
   have q:=E c d (m+1) z;have o:=E d c m (bl z)
   gQ ((E c d m _).1.trans<|(dK (·+·) (dK (·+·) (z4 _ q.1) (z4 _ ((z4 cg q.2).trans<|(fL
    ..).trans (z4 _ o.1)))) ((z4 (B m) (z4 (e6 m) ((z4 bl q.2).trans<|(fL ..).trans<|(z4 _
    o.2).trans (neg_neg _)))).trans<|show _=B m (P.d m (cg (bl (bl z))))+c•B m (e6 m (bl (bl
    (bl z))))by
       cases m;exacts[(c7 ..).trans (z4 (B 0 _+·) ((B 0).map_smul c (bl _))),
        (z4 _ (E c d _ _).1).trans (by
         simp only[c7,cS,show B _ (B _ _)=0 from bM (w _) _,ek];rfl)])).trans<|
      (show _=(0:v _→₀R)by
       dsimp only[e6];simp only[c7,cS,ei P,zero_add,smul_neg,smul_add,T h,eq_sub_of_add_eq (i
        m _)];rw[add_right_comm,<-add_sub_assoc,<-add_assoc (_-_)];exact add_neg_eq_zero.mpr (z4
         (·+_) (f8 ..))).trans (cj cg).symm)
    ((E c d m _).2.trans<|by
     rw[q.2,fL,neg_neg];exact(bM (O d c (fv d c▸h)) _).trans (cj bl).symm)) n
 have Z n:∀c d,c*d=t->(∀s:M,c•s=0->∃u,d•u=s)-> (∀s:M,d•s=0->∃u,c•u=s)->∀z,D c d n z=0->∃o,D c d (n+
  1) o=z:=Nat.rec (fun c d h a _ z (H:P.d 0 _+c•_=0)=>by
   let e:v 0→₀R:=bl z
   have⟨s,k⟩:=a _ ((P.ε.map_smul c e).symm.trans<|by
    have q:=z4 P.ε H;rwa[c7,fp P,zero_add,cj]at q);obtain⟨u,rfl⟩:=P.ε_surj s
   have⟨o,M⟩:=P.exact_zero (e-d•u) (by rw[dU,cS,k];exact sub_self _)
   have⟨l,g⟩:=P.exact_succ 0 (cg z+c•o+B 0 u) (by
    rw[c7,c7,cS,M,f,smul_sub,T h,<-add_sub_assoc,f8];exact H)
   have m:=dB (-o) (-u);have r:=dB l (dd (-o) (-u))
   exact⟨_,gQ (((E c d 0 _).1.trans<|dK (·+·) (dK (·+·) (z4 (P.d 1) r.1) (z4 (c• ·) ((z4 cg
    r.2).trans m.1))) (z4 (B 0) ((z4 bl r.2).trans m.2))).trans<|by rw[g,fL,smul_neg];abel)
    (((E c d 0 _).2.trans<|(z4 (-D d c 0 ·) r.2).trans<|z4 (-·) (dK (·+·) (z4 (P.d 0) m.1)
      (z4 (d• ·) m.2))).trans<|show _=e by rw[fL,M,smul_neg];abel)⟩)
  (fun m O c d h a b z H=>by
   have⟨l,k⟩:=O d c (fv d c▸h) b a _ (neg_eq_zero.mp<|(E c d m z).2.symm.trans<|(z4 bl H).trans
    (cj _))
   let o:=dd (0:v (m+3)→₀R) (-l);let e:=D c d (m+2);let g:=z-e o;let s:=E c d
   have G u y (n:bl u= -y):bl (e u)=D d c _ y:=by rw[(s _ u).2,n,(D d c _).map_neg,neg_neg]
   have q:bl g=0:=(bl.map_sub z _).trans<|fU.mpr ((G o l (dB _ (-l)).2).trans k).symm
   have F k u (n:bl u=0):cg (D c d (k+1) u)=P.d (k+1) (cg u):=(s k u).1.trans<|(dK (·+·) (z4 (_+
    c• ·) ((z4 cg n).trans (cj _))) ((z4 (B k∘ₗe6 k) ((z4 bl n).trans (cj _))).trans (cj
    _))).trans (by rw[smul_zero,ek,ek])
   have⟨u,Q⟩:=P.exact_succ _ (cg g)<|(F m g q).symm.trans<|(z4 cg<|((D c d _).map_sub z _).trans<|
    (dK (·-·) H (bM (V _ c d h) o)).trans (sub_zero _)).trans (cj _)
   let C:gv v (m+2)→₀R:=0;let w:=dd u C;have r:=dB u C
   exact⟨w+o,(c7 e w o).trans<|(z4 (·+e o)<|show e w=g from gQ ((F (m+1) w r.2).trans<|(z4 (P.d _)
    r.1).trans Q) ((G w C (r.2.trans neg_zero.symm)).trans<|(cj (D d c _)).trans q.symm)).trans
    (f8 z _)⟩) n
 ⟨gv v,D x y,p∘ₗP.ε,fun n=>V n _ _ W,fu fun _=>show p (P.ε (P.d 0 _+x•_))=0 by
   rw[c7,fp P,zero_add];exact(Y _).2 ⟨_,(cS P.ε x _).symm⟩,
  A.comp P.ε_surj,
  fun(z:v 0→₀R) H=>let⟨s,k⟩:=(Y _).1 H;let⟨u,Q⟩:=P.ε_surj s
   let⟨o,M⟩:=P.exact_zero (z-x•u) (by rw[dU,cS,Q,k];exact sub_self _)
   let r:=dB o u;⟨dd o u,(dK (·+·) (z4 _ r.1) (z4 _ r.2)).trans<|M.symm▸f8 z _⟩,
  fun n=>Z n _ _ W X K⟩
end
private noncomputable def FreeRes.homEquiv {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
 (P Q : FreeRes R M) (F : Type u) [CommRing F] [Algebra R F] (n : ℕ) :P.hom F n≃ₗ[F]Q.hom F n:=
 have f:=gk P Q .id;have g:=gk Q P .id
 .ofLinearMap (fX P Q f.2 n) (fX Q P g.2 n) (iG Q P g.2 f.2 (fu fun x=>(bM f.1 _).trans (bM
  g.1 x)) n) (iG P Q f.2 g.2 (fu fun x=>(bM g.1 _).trans (bM f.1 x)) n)
private noncomputable def FreeRes.baseChange {R₀ M₀ R N γ : Type u} [CommRing R₀] [AddCommGroup M₀]
 [Module R₀ M₀] [CommRing R] [Algebra R₀ R] [AddCommGroup N] [Module R N] [Module R₀ N]
 [IsScalarTower R₀ R N] (P : FreeRes R₀ M₀) (bR : Basis γ R₀ R) (eN : TensorProduct R₀ R M₀ ≃ₗ[R] N)
 :FreeRes R N:=
 let e:=fB R fun i=>eN (1⊗ₜP.ε (ca i 1))
 let S:=R₀;have E w:e (eu S R w)=eN (1⊗ₜP.ε w):=bM (cV fun _=>by
  simp[e,S]:fT S e∘ₗ_=eN.restrictScalars S∘ₗTensorProduct.mk S R M₀ 1∘ₗP.ε) w
 have D {A B}(x:A→₀R) (f:(B→₀S)→ₗ[S]A→₀S) (h:∀c,∃y,f y=gY (bR.coord c) x):∃y,ad f y=x:=by
  choose g I using h;have⟨s,H⟩:=jo bR x
  exact⟨∑c∈s,bR c•eu S R (g c),by
   simp_rw[dS,cS,show ∀w,ad f _=eu S R (f w)from bM (ft f),I];exact H⟩
 ⟨P.idx,fun n=>ad (P.d n),e,
  fun n=>by rw[<-d3,P.d_comp_d];exact cV fun _=>by simp[ad],
  cV fun _=>by rw[fq,ad,d9,el];exact(E _).trans (by simp[fp P]),
  fun n=>let⟨t,h⟩:=eN.surjective n;h▸TensorProduct.inductionOn t
   (fun r m=>let⟨x,h⟩:=P.ε_surj m;⟨r•eu S R x,by rw[cS,E,h,<-cS];simp[smul_tmul']⟩)
   fun _ _ ⟨x,a⟩ ⟨y,b⟩=>⟨x+y,by simp[a,b]⟩,
  fun x G=>D x _ fun c=>P.exact_zero _<|(bM (show P.ε∘ₗ_=(TensorProduct.lid R₀ M₀).toLinearMap∘ₗ
   (bR.coord c).rTensor M₀∘ₗfT S (eN.symm.toLinearMap∘ₗe)from lhom_ext fun i r=>by
     rw[fq,f9,mapRange_single,<-gZ i,fq,cS];simp[e,(cS eN.symm r _).trans (z4 _
      (eN.symm_apply_apply _)),smul_tmul'])
    x).trans (by simp[G]),
  fun n x h=>D x _ fun c=>P.exact_succ n _ (by rw[<-iR bR,h,cj])⟩
private lemma f3 :∀{F A C}[Field F][AddCommGroup A][Module F A][AddCommGroup C][Module F C][Finite
 F A](g:A→ₗ[F]C),Surjective g->Finite F C/\dz F C<=dz F A:=fun _ h=>⟨.of_surjective _ h,
 LinearMap.finrank_le_finrank_of_surjective h⟩
section
variable {R M N F : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
 [Field F] [Algebra R F]
private lemma jJ :∀{E}[AddCommGroup E][Module R E] (P:FreeRes R M) (Q:FreeRes R E) (C:FreeRes R N)
 k [Finite F (P.hom F (k+1))][Finite F (Q.hom F k)](l:(C.idx (k+1)→₀F)→ₗ[F]P.idx (k+1)→₀F) (r:(C.idx
 (k+1)→₀F)→ₗ[F]Q.idx k→₀F),(∀x∈C.cyc F (k+1),r x=0->l x∈P.cyc F (k+1))-> (∀x∈C.cyc F (k+1),r x∈Q.cyc
 F k)-> (∀x u,r x=0->P.bdry F (k+1) u=l x->∃w,C.bdry F (k+1) w=x)-> (∀v,∃w,r (C.bdry F (k+1) w)=
 Q.bdry F k v)->Finite F (C.hom F (k+1))/\ dz F (C.hom F (k+1))<=dz F (P.hom F (k+1))+dz F (Q.hom
 F k):=fun{_ _ _} P Q C k {_ _} l r T S O L=>by
 have q {X Y Z}[AddCommGroup X][Module F X][AddCommGroup Y][Module F Y][AddCommGroup Z][Module F
  Z][Finite F Z](g:X→ₗ[F]Y) (u:Surjective g) (f:X→ₗ[F]Z) (v:ker f<=ker g):=
  have i:=ker_eq_bot.mp (ker_liftQ_eq_bot' _ f rfl)
  have:=Module.Finite.of_injective _ i
  (f3 (liftQ _ g v) fun y=>let⟨x,e⟩:=u y;⟨mkQ _ x,e⟩).imp_right (·.trans
   (LinearMap.finrank_le_finrank_of_injective i))
 let c:=(C.cyc F (k+1)).subtype;let B:=C.bdr F (k+1);let s:=r∘ₗc;let K:=ker s;let D:=(B⊔K).map B.mkQ
 have⟨_,G⟩:=q (fm D (B.mkQ∘ₗK.subtype) fun x=>⟨x,mem_sup_right x.2,rfl⟩)
  (fun⟨_,_,v,e⟩=>let⟨_,b,y,H,h⟩:=mem_sup.mp v
   ⟨⟨y,H⟩,gy ((by rw[<-h,c7,hh.mpr b,zero_add]:B.mkQ y=_).trans e)⟩)
  (mkQ (P.bdr F _)∘ₗfm _ (l∘ₗc∘ₗK.subtype) fun x=>T _ x.1.2 x.2)
  fun x h=>let⟨u,e⟩:=hh.mp h;gy (hh.mpr (O _ u x.2 e))
 have⟨_,A⟩:=q (D.mkQ∘ₗB.mkQ) (D.mkQ_surjective.comp B.mkQ_surjective)
  (mkQ (Q.bdr F k)∘ₗfm _ s fun z=>S _ z.2) fun z h=>let⟨v,e⟩:=hh.mp h
   let⟨w,I⟩:=L v;let b:C.cyc F _:=⟨_,jy C _ w⟩;hh.mpr ⟨z,by
    simpa using add_mem (mem_sup_left (show b∈B from⟨w,rfl⟩)) (mem_sup_right (show z-b∈K from show r
     (z.1-_)=0 by rw[dU,I,e];exact sub_self _)),rfl⟩
 have:Finite F _:= .of_submodule_quotient D;exact⟨this,by
  have J:=D.finrank_quotient_add_finrank;dsimp only[FreeRes.hom,B,dz]at G A J ⊢;omega⟩
private lemma kN :∀(P:FreeRes R M) (B:∀r,(P.idx r→₀R)→ₗ[R]_){x y},dq R F x=0->dq R F y=0->∀E a b
 c e u,
 let T:FreeRes R N:=⟨gv P.idx,g2 P.d B x y,E,a,b,c,e,u⟩
 (∀n,(∀r≤n,Finite F (P.hom F r))->Finite F (T.hom F n)/\ dz F (T.hom F n)<= ∑r:Fin (n+1),dz F
  (P.hom F (n-r.1)))/\
 ∀{I:ℕ->Type u}[∀r,Fintype (I r)] (V:∀r,I r->Prop),(∀a,¬V 0 a)-> ∀(f:∀r,{a // ¬V r a} ≃ {a // V (r+
  1) a}) (z:∀r,I r->P.cyc F r) (b:∀r,Basis (I r) F (P.hom F r)),(∀r a,b r a=mkQ _ (z r a))-> (∀r a,
  ad (B r) (z r a.1).1=(z (r+1) (f r a).1).1)-> ∀n,Finite F (T.hom F n)/\dz F (T.hom F
  n)<=Nat.card (I n):=by
 intro P B x y J H _ _ _ _ _ _ T;let v:=P.idx;let D:=g2 P.d B;let s r:=ad (F:=F) (B r)
 let i:=P.bdry F;let p:=T.bdry F;let q:=T.cyc F;let t:=T.bdr F
 have Z {X} k {c}(h:dq R F c=0) (g:(_⊕X→₀R)→ₗ[R]_):ad (P.d k∘ₗcg+c•g)=i k∘ₗcg:=by
  rw[hU,d3,gO.1.1,f1,h,zero_smul,ek];rfl
 have U m c d (h:dq R F c=0):ad (D c d (m+1))=fe (i (m+1)∘ₗcg+s m∘ₗe6 m∘ₗbl∘ₗbl) (ad (D
  d c m)∘ₗbl):=(gO.2 _ _).trans<|dK fe ((hU ..).trans<|dK (·+·) (Z _ h _) ((d3 ..).trans<|z4
  _<|(d3 ..).trans<|dK (·∘ₗ·) (by cases m;exacts[g7,gO.1.1]) ((gK _).trans (z4 (·∘ₗ_)
  gO.1.2)))) (gK _)
 have X o a:=(bM (Z 0 J bl) (dd o a)).trans (z4 (i 0) (dB o a).1)
 have M k z:cg (p (k+1) z)=i (k+1) (cg z)+s k (e6 k (bl (bl z)))/\ bl (p (k+1) z)= -p k (bl
  z):=by
  change cg (ad (D x y _) z)=_/\bl (ad (D x y _) z)=_;rw[U k x y J,show ad (D y x k)=p k
   from Nat.rec ((Z 0 H _).trans (Z 0 J _).symm) (fun m O=>by
   change _=ad (D x y _);rw[U m y x H,U m x y J,O];rfl) k];exact gH _ _ z
 have N k c d:=let r:=dB c d;(M k (dd c d)).imp
  (·.trans<|dK (·+·) (z4 _ r.1) (z4 (s k<|e6 k<|bl ·) r.2)) (·.trans<|z4 (-p k ·) r.2)
 have O {k}(z:q (k+1)):bl z.1∈q k:=by
  cases k;exacts[trivial,neg_eq_zero.mp<|(M _ z.1).2.symm.trans<|(z4 bl z.2).trans (cj _)]
 have C {k}(u:v (k+1)→₀F):f4 (k+1) u=dd u 0:=by simp[dd];rfl
 have Q {k}(z:gv v (k+1)→₀F) (h:bl z=0):f4 (k+1) (cg z)=z:=gQ (by rw[C,(dB ..).1]) (by
  rw[C,(dB ..).2,h])
 have A {m}{a b} g (e:p m b=0):p (m+1) (dd a b)=0:=
  let r:=N m a b;gQ ((r.1.trans g).trans (cj _).symm) ((r.2.trans<|e.symm▸neg_zero).trans (cj
   _).symm)
 have S {k}(u:v k→₀F):e6 k (f4 k u)=u/\(u∈P.cyc F k↔f4 k u∈q k):=by
  rcases k with _ | _ | m; · exact⟨rfl, .rfl⟩
  · rw[C];exact⟨(dB u 0).1,(X u 0).trans,(X u 0).symm.trans⟩
  · have r:s m (e6 m (bl (0:gv v (m+1)→₀F)))=0:=cj (s m∘ₗe6 m∘ₗbl)
    rw[C];exact⟨(dB ..).1,fun h=>A ((dK (·+·) h r).trans (ek _)) (cj _),fun h=>(ek
     _).symm.trans<|(z4 (_+·) r.symm).trans<|(N m u 0).1.symm.trans<|(z4 cg h).trans (cj _)⟩
 have K {k}(u:P.cyc F k):dd 0 (f4 k u.1)∈q (k+1):=by
  cases k;exacts[(X 0 _).trans (cj _),A (by
   rw[C,(dB ..).2,cj (e6 _),cj (s _),ek];exact cj _) ((S u.1).2.1 u.2)]
 have L k o (u:P.cyc F k):p (k+1) (dd o (dd 0 (f4 k u.1)))=dd (i (k+1) o+s k u.1) 0:=
  let r:=N k o _;gQ (r.1.trans<|(z4 (_+s k ·)<|(z4 _ (dB 0 _).2).trans (S u.1).1).trans (dB _
   0).1.symm) (r.2.trans<|(neg_eq_zero.mpr (K u)).trans (dB _ 0).2.symm)
 refine⟨Nat.rec
   (fun g=>have:=g 0 le_rfl;f3 (mapQ _ _ .id fun _ ⟨o,e⟩=>
    ⟨dd o 0,(X o 0).trans e⟩) (ind fun u=>⟨mkQ _ u,rfl⟩))
   fun k G g=>by
    have⟨_,b⟩:=G fun r h=>g r (by omega);have:=g (k+1) le_rfl
    exact(jJ P T T k cg bl (fun u c h=>(S _).2.2 ((z4 (p k) (Q u h)).trans c)) (fun u c=>O ⟨u,
     c⟩) (fun u o h d=>⟨_,(L k o 0).trans<|by
     rw[ZeroMemClass.coe_zero,cj,ek,<-C];exact(z4 _ d).trans (Q u h)⟩) fun u=>⟨dd 0 (-u),(N k 0
     _).2.trans<|by rw[fL,neg_neg]⟩).imp_right (·.trans<|(add_le_add le_rfl b).trans_eq<|by
      rw[eq_comm,sum_univ_succ,val_zero];exact z4 (_+·) (sum_congr rfl fun _ _=>z4 (dz _<|P.hom F
       ·) (Nat.succ_sub_succ ..))),?_⟩
 intro I _ V c f z b v D n;classical
 let U r:={a // ¬V r a};let G:=c9 U
 let _:∀r,Fintype (G r) | 0=>Subtype.fintype _ | _+1=>instFintypeSum _ _
 let W r (u:U r):q r:=⟨f4 r (z r u.1).1,(S _).2.1 (z r u.1).2⟩
 let Z m (u:U m):q (m+1):=⟨dd 0 (W m u).1,K (z m u.1)⟩
 let x:∀r,G r->q r | 0=>W 0 | m+1=>Sum.elim (W (m+1)) (Z m)
 let Y r a:=(t r).mkQ (x r a);let e r:=(Fintype.range_linearCombination F (Y r)).ge
 have w r (u:P.cyc F r):mkQ _ ⟨f4 r u.1,(S _).2.1 u.2⟩∈span F (.range ((t r).mkQ∘W r)):=by
  let d:=(b r).repr (mkQ _ u);have e:=(b r).sum_repr (mkQ _ u);let g a:=d a•(z r a).1
  simp only[v,<-cS,<-dS]at e;have⟨o,K⟩:=(fo _).mp e.symm
  have⟨l,h⟩:∃l,p r l=f4 r (i r o+∑a:{a // V r a},g a.1):=by
   cases r;exacts[⟨dd o 0,(X o 0).trans<|
     by rw[sum_eq_zero fun a _=>(c _ a.2).elim,ek];rfl⟩,
    ⟨_,(L _ o (∑a,d (f _ a).1•z _ a.1)).trans<|
     by
      simp only[<-C,fx,SetLike.val_smul,dS,cS,s,D];exact z4 (f4 _<|_+·) ((f _).sum_comp (g
       ·.1))⟩]
  rw[show(t r).mkQ ⟨f4 r u.1,_⟩=mkQ _ (∑a,d a.1•W r a)from(fo _).mpr ⟨l,by
   rw[h,(K:i r o=_),coe_subtype,Submodule.coe_sub,fx,show ∑a,(d a•z r a).1=∑a,g a from rfl,
    <-Fintype.sum_subtype_add_sum_subtype (V r) g,add_comm (∑a:{a // V r a},_),<-sub_sub,f8]
   simp[g,W];rfl⟩,dS]
  exact sum_mem fun a _=>by rw[map_smul];exact smul_mem _ _ (subset_span ⟨a,rfl⟩)
 have X k (a:U k->F):=(dS bl _ univ).trans<|sum_congr rfl fun y _=>(cS bl (a y) (Z k
  y).1).trans<|z4 _ (dB 0 _).2
 let l:∀r,(G r->F)->U r->F | 0=>id | _+1=>(· ∘ .inl)
 have g r:∀u,(t r).mkQ u∈span F (.range (Y r)):=Nat.rec (w 0) (fun m J u=>by
  have⟨c,E⟩:=e m (J ⟨bl u.1,O u⟩)
  simp only[Fintype.linearCombination_apply,Y,<-cS,<-dS]at E;have⟨o,K⟩:=(fo _).mp E.symm
  let d:q (m+1):=u- ⟨_,jy T _ (dd 0 (-o))⟩- ∑a,l m c a•Z m a
  have h:bl d.1=∑a,c a•(x m a).1- ∑a,l m c a•(W m a).1:=by
   refine((dU bl _ _).trans (z4 (·-_) (dU bl _ _))).trans ?_;rw[((N m 0 _).2.trans (z4 (-·)
    (fL (p m) o))).trans (neg_neg _),(K:p m
     o=_),coe_subtype,Submodule.coe_sub,sub_sub_cancel,fx,fx];exact z4 (_-·) (X m _)
  have i:=Q d.1<|by
   cases m; · exact h.trans (sub_self _)
   · dsimp only[G,c9]at c h;rw[Fintype.sum_sum_type]at h;have h:=h.trans (add_sub_cancel_left
     ..)
     refine h.trans<|sum_eq_zero fun a _=>by
      rw[Fintype.linearIndependent_iff.mp ((b _).linearIndependent.comp (fun y=>(f _ y).1) fun _ _
       e=>(f _).injective (gy e)) (c<| .inr ·) ?_ a,zero_smul]
      simp only[Function.comp_apply,v,<-cS,<-dS];refine hh.mpr ⟨-cg d.1,(fL ..).trans<|
       neg_eq_of_add_eq_zero_right ?_⟩;simpa[fx,W,(S _).1,s,D]using(z4 (fun w=>_+s _ (e6 _ w))
       ((z4 bl h).trans (X _ _))).symm.trans ((M _ d.1).1.symm.trans<|(z4 cg d.2).trans (cj _))
  have j:=i.symm▸d.2;rw[show(t _).mkQ u=mkQ _ ⟨_,j⟩+∑a,l m c a•Y (m+1) (.inr a)by
   rw[show(⟨_,_⟩:q _)=d from gy i];simp only[d,Y,x,Sum.elim_inr,<-cS,<-dS,<-map_add]
   rw[←sub_eq_zero,←map_sub];exact hh.mpr ⟨dd 0 (-o),
    (z4 Subtype.val (by abel:u-(u-_-_+_)=⟨_,_⟩)).symm⟩]
  exact add_mem (span_mono (by rintro _ ⟨a,e⟩;exact⟨.inl a,e⟩) (w _ ⟨_,(S _).2.2 j⟩)) (sum_mem fun a
   _=>smul_mem _ _ (subset_span ⟨.inr a,rfl⟩))) r
 exact(f3 (Fintype.linearCombination F (Y n))<|ind fun u=>e n (g n u)).imp_right
  (·.trans_eq<|(Module.finrank_fintype_fun_eq_card F).trans<|(Fintype.card_congr<|show G n ≃ I n
   from match n with
   | 0=> .subtypeUnivEquiv c
   | m+1=>
    (Equiv.sumCongr (.refl _) (f m)).trans<|(Equiv.sumComm ..).trans (.sumCompl _)).trans
     Nat.card_eq_fintype_card.symm)
end
private noncomputable def FreeRes.cone {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
 [AddCommGroup N] [Module R N] (P : FreeRes R M) (τ : M →ₗ[R] M) (hτ : Injective τ) (π : M →ₗ[R] N)
 (hπ : Surjective π) (hex : ∀ m, π m = 0 ↔ ∃ y, τ y = m) :FreeRes R N:=
 let f:=f6 P P τ;let v:=gk P P τ;have C x:P.ε (f 0 x)=τ (P.ε x):=bM v.1 x
 have E k x:P.d k (f (k+1) x)=f k (P.d k x):=bM (v.2 k) x
 have A k z:cg (iQ P.d f (k+1) z)=P.d (k+1) (cg z)+f (k+1) (bl z)/\ bl (iQ P.d f (k+1) z)=
  -P.d k (bl z):=gH _ _ z
 ⟨c9 P.idx,iQ P.d f,π∘ₗP.ε,fun n=>by
    cases n;exacts[fu fun z=>show P.d 0 _+f 0 _=0 by rw[(A 0 z).1,(A 0 z).2];simp[ei P,E],
     fu fun z=>let r:=A _ z;gQ
      (((A _ _).1.trans<|by rw[r.1,r.2];simp[ei P,E]).trans (cj cg).symm)
      (((A _ _).2.trans<|by rw[r.2];simp[ei P]).trans (cj bl).symm)],
  fu fun _=>show π (P.ε (P.d 0 _+f 0 _))=0 by rw[c7,fp P,zero_add,C];exact(hex _).2 ⟨_,rfl⟩,
  hπ.comp P.ε_surj,
  fun(x:P.idx 0→₀R) F=>let⟨m,H⟩:=(hex _).1 F;let⟨b,I⟩:=P.ε_surj m
    let⟨a,J⟩:=P.exact_zero (x-f 0 b) (by rw[dU,C,I,H];exact sub_self _)
    ⟨dd a b,show P.d 0 _+f 0 _=x by simp[dB,J]⟩,
  fun k z B=>by
   obtain⟨w,D⟩:∃w,P.d k w=bl z:=match k,z,B with
    | 0,(z:_⊕_→₀R),B=>P.exact_zero _<|hτ<|by
     rw[cj,<-C,show f 0 (bl z)= -P.d 0 (cg z)from eq_neg_of_add_eq_zero_right B,fL,fp P,
      neg_zero]
    | m+1,(z:_⊕_→₀R),B=>
     P.exact_succ m _<|neg_eq_zero.mp<|(A m z).2.symm.trans<|(z4 bl B).trans (cj _)
   have⟨u,G⟩:=P.exact_succ k (cg z+f (k+1) w) (by
    rw[c7,E,D];cases k;exacts[B,(A _ z).1.symm.trans<|(z4 cg B).trans (cj _)])
   exact⟨dd u (-w),gQ ((A k _).1.trans<|by simp[dB,G]) ((A k _).2.trans<|by simp[dB,D])⟩⟩
private lemma g4 :∀{k I}[CommRing k]{n}(g:Fin n->I→₀k) u,piFinsupp g u=∏t,g t (u t):=fun g u=>by
 classical
 simp only[piFinsupp,gJ,single_apply,Finset.sum_ite_eq',Fintype.mem_piFinset,
  Finsupp.mem_support_iff];split_ifs with h; · rfl
 · have⟨t,e⟩:=not_forall.mp h;exact(prod_eq_zero (mem_univ t) (not_not.mp e)).symm
private noncomputable abbrev dH (k F : Type u) [Field k] [CommRing F] [Algebra k F] :
 Algebra (cO k F) F:=(lmul' k (S:=F)).toRingHom.toAlgebra
private noncomputable abbrev dJ:=dH
section
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F] (b : Basis (Option ι) k F)
private lemma gh :∀i,fK b (b (some i))=ca i 1:=fun _=>by ext;simp[normProj]
private lemma jK :b none=1->fK b 1=0:=fun h=>by ext;simp[normProj,<-h]
private noncomputable def ed n (r : cO k F) (v : Fin n -> F):=
 (piFinsupp (fK b<|v ·)).mapRange (· •r) (zero_smul k r)
private lemma fW :∀{n} r (u:Fin n->ι),ed b n r (b<|some<|u ·)=ca u r:=fun r u=>by
 classical ext w;simp only[ed,eI,g4,gh];by_cases h:u=w; · simp[h]
 · have⟨t,e⟩:=not_forall.mp (mt funext h)
   rw[prod_eq_zero (mem_univ t) (by simp[e]),zero_smul,single_eq_of_ne' h]
private lemma jn r w :ed b 0 r w=ca elim0 r:=elim w _▸fW b r _
private noncomputable def gu n r (v : Fin (n + 1) -> F):=
 ed b n (r*(v 0⊗ₜ1)) (ew v)+(∑j:Fin n,(-1:ℤ)^(j.1+1)•ed b n r (contractTuple j v))+(-1:ℤ)^(n+
  1)•ed b n (r*(1⊗ₜv (last n))) (initTuple v)
private noncomputable def dY n :((Fin (n+1)->ι)→₀cO k F)→ₗ[cO k F](Fin n->ι)→₀cO k F:=fB _ fun
 u=>gu b n 1 (b<|some<|u ·)
private noncomputable def h6 n :((Fin n->ι)→₀cO k F)→ₗ[k](Fin (n+1)->ι)→₀cO k F:=
 lsum k fun u=>TensorProduct.lift ⟨⟨fun x=>⟨⟨fun y=>(fZ (@dr n (fun _=>ι) · u) (fK b x)).mapRange
  (· •(1⊗ₜy)) (zero_smul k _),
    fun _ _=>by ext;simp[tmul_add,smul_add]⟩,fun _ _=>fE fun _=>by
     simp only[eI,g6,tmul_smul];exact smul_comm ..⟩,
   fun _ _=>by ext;simp[mapDomain_add,add_smul]⟩,fun _ _=>by ext;simp[mapDomain_smul,mul_smul]⟩
private lemma gL :∀{n}(u:Fin n->ι) x y,h6 b n (ca u (x⊗ₜy))=
 (fZ (dr · u) (fK b x)).mapRange (· •(1⊗ₜy)) (zero_smul k _):=fun _ _ _=>by simp[h6]
private lemma jE :b none=1-> (∀z,dY b 0 (h6 b 0 z)+ca elim0 (1⊗ₜlmul' k (z elim0))=z)/\ ∀n z,
 dY b (n+1) (h6 b (n+1) z)+h6 b n (dY b n z)=z:=fun G=>by
 have E:=jK b G;have B {m A}{f g:Fin (m+1)->A} a s:f=g:=funext (cases a s)
 have T {m A}(w:Fin (m+1)->A):dr (w 0) (ew w)=w:=B rfl fun _=>rfl;let g:=h6 b;let d:=dY b
 have J {m}(x y:F) (v:Fin m->F):g m (ed b m (x⊗ₜy) v)=ed b (m+1) (1⊗ₜy) (dr x v):=fE fun q=>(bM
  (show lapply q∘ₗg m∘ₗgY (toSpanSingleton k _ (x⊗ₜ[k]y))=toSpanSingleton k _ (1⊗ₜy)∘ₗmulLeft k
  (fK b x (q 0))∘ₗlapply (ew q)from cV fun u=>by
     simp only[g,fq,f9,mapRange_single,LinearMap.toSpanSingleton_apply,el,gL,lapply_apply,
      eI];change _•_=(_*_:k)•_;congr 1;by_cases h:u=ew q
     · subst h;conv_lhs=>arg 2;rw[<-T q]
       rw[gC (f:=(@dr m (fun _=>ι) · (ew q))) fun _ _ e=>congrFun e 0];simp
     · exact(iJ _ _ fun⟨_,e⟩=>h (funext fun j=>congrFun e j.succ)).trans (by simp[h])) (piFinsupp
       _)).trans
   (by simp[ed,g4,prod_univ_succ];rfl)
 have H {m} s r (w:Fin m->F):s•ed b m r w=ed b m (s*r) w:=by ext;simp[ed]
 have D {m}(w:Fin (m+1)->ι) r:d m (single w r)=r•gu b m 1 (b<|some<|w ·):=by
  dsimp only[d,dY];rw[<-gZ w r,cS,d9,el]
 have K {m}(f:((Fin m->ι)→₀cO k F)→ₗ[k]_) (h:∀u o y,f (ca u (b o⊗ₜy))=ca u (b o⊗ₜy)) z:f z=z:=bM
  (lhom_ext' fun u=>TensorProduct.ext (b.ext fun o=>fu (h u o)):f= .id) z
 refine⟨K (fT k (d 0)∘ₗg 0+lsingle (R:=k) elim0∘ₗTensorProduct.mk k F F 1∘ₗ(lmul' k).toLinearMap∘ₗ
  lapply elim0) fun u o y=>by
   rw[elim u elim0];change d 0 (g 0 _)+_=_;cases o
   · simp[g,G,gL,E]
   · simp[g,gL,gh,D,gu,jn,mul_add,
      show last 0=(0:Fin 1)from rfl,<-single_add,<-single_neg,fv y],
  fun n=>K (fT k (d _)∘ₗg _+g n∘ₗfT k (d n)) fun u o y=>by
   let v t:=b (some (u t));change d _ (g _ _)+g n (d n _)=_;rcases o with _ | i
   · simp only[g,G,gL,E,mapDomain_zero,mapRange_zero,cj,zero_add,D,gu,eW,
      smul_add,Finset.smul_sum,smul_comm _ (_:ℤ),H,e9,eX,dS,map_zsmul,c7,
      J,show ∀r w,ed b (n+1) (1⊗ₜr) (dr 1 w)=0 from fun _ _=>by
       ext;simp[ed,g4,prod_univ_succ,E],zsmul_zero,sum_const_zero,ek]
     exact(z4 _ (T v)).trans (fW b _ u)
   · let x:=b (some i);let c:Fin (n+2)->F:=dr x v
     rw[show g _ _=ca (dr i u) (1⊗ₜy)by simp[g,gL,gh],D,D,
      show(b<|some<|(@dr (n+1) (fun _=>ι) i u) ·)=c from B rfl fun _=>rfl,
      gu,gu,sum_univ_succ]
     simp only[val_zero,Fin.val_succ,pow_succ (-1:ℤ),mul_neg_one,neg_smul,smul_neg,sum_neg_distrib,
      smul_add,Finset.smul_sum,smul_comm _ (_:ℤ),H,eW,e9,eX,show c 0=x from rfl,c7,fL,dS,
      map_zsmul,J,show ew c=v from rfl,show ∀r,ed b _ r v=ca u r from(fW b · u),show
      contractTuple 0 c=dr (x*v 0) (ew v)from B rfl fun _=>rfl,show ∀j:Fin n,contractTuple j.succ
      c=dr x (contractTuple j v)from fun _=>
       B rfl fun _=>by simp[c,contractTuple],
      show initTuple c=dr x (initTuple v)from B rfl fun _=>rfl]
     rw[show c (last _)=v (last n)from rfl];dsimp only[x];rw[smul_single',e9,eW,eX,pow_zero,
      el];abel⟩
private noncomputable def c5 (hb : b none = 1) :
 @FreeRes (cO k F) F _ _ (dJ k F).toModule:=
 let _:=dJ k F;have c:=jE b hb;let d:=dY b;let o:=h6 b;let l:=lmul' k (S:=F)
 let e:((Fin 0->_)→₀_)→ₗ[cO k F]F:=⟨⟨fun z=>l (z elim0),fun _ _=>by simp⟩,fun r _=>dZ l r _⟩
 have B:e∘ₗd 0=0:=cV fun _=>show l (d 0 _ _)=0 by
  simp[l,d,dY,gu,jn,show last 0=(0:Fin 1)from rfl]
 ⟨fun n=>Fin n->ι,d,e,fun n=>
    have A m (h:∀q,d m (o m (d m q))=d m q):d m∘ₗd (m+1)=0:=cV fun u=>by
     have e:=z4 (d m) (c.2 m (ca (ew u) (b (some (u 0))⊗ₜ1)));rw[c7,h,add_eq_right]at e
     simpa[gL,gh,<-one_def,(funext (cases rfl fun _=>rfl):dr (u 0) (ew u)=u)]using e
    Nat.rec (A 0 fun q=>by simpa[d,show lmul' k (dY b 0 q _)=0 from bM B q]using c.1 (d 0 q)) (fun
     m D=>A _ fun q=>by simpa[d,show dY b m _=0 from bM D q]using c.2 m (d _ q)) n,B,
  fun x=>⟨ca elim0 (x⊗ₜ1),show l _=x by simp[l]⟩,
  fun z h=>⟨o 0 z,by simpa[d,show lmul' k (z elim0)=0 from h]using c.1 z⟩,
  fun n z h=>⟨o (n+1) z,by simpa[d,show dY b n z=0 from h]using c.2 n z⟩⟩
private noncomputable abbrev e4:=@c5
private lemma jd :∀(h:b none=1) n,let _:=dJ k F;(e4 b h).bdry F n=normDiff b n:=fun _ n=>by
 let R:=cO k F;let _:=dJ k F
 have A r w:eu R F (ed b n r w)=normChainGen b n (lmul' k r) w:=fE fun _=>(cS (lmul' k) _
  r).trans (by simp[normChainGen,gU,fv])
 refine cV fun u=>(show ad (dY b n) (ca u 1)=eu R F (gu b n 1 (b<|some<|u ·))by
  erw[d9,el,dY,d9,show(1:R)•_=_ from fE fun _=>eW _];rfl).trans ?_
 erw[d9,el]
 simp only[gu,eW,c7,dS,map_zsmul,A,lmul'_apply_tmul,eX,map_one,show ew (b<|some<|u ·)=(b<|
  some<|ew u ·)from rfl,show initTuple (b<|some<|u ·)=(b<|some<|initTuple u ·)from rfl,show ∀v c,
  normChainGen b n c (b<|some<|v ·)=ca v c from fun v c=>by
   simpa[show dq R F (c⊗ₜ1)=c from eX c]using(A (c⊗ₜ1) _).symm.trans (z4 _ (fW b _ v))]
private noncomputable def fJ (a : F) :∀r,((Fin r->ι)→₀k)→ₗ[k]((Fin (r+1)->ι)→₀k)
 | 0=>fB k fun _=>fZ (dr · elim0) (fK b a)
 | m+1=>fB k fun u=>fZ (dr · u) (fK b a) -
  fZ (dr (u 0)) (fJ a m (ca (ew u) 1))
private noncomputable def qEq {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
 [AddCommGroup N] [Module R N] {f g : N →ₗ[R] M} (e : f = g) {C D : Submodule R M} (c : C = D) :
 (C ⧸ (LinearMap.range f).comap C.subtype) ≃ₗ[R] (D ⧸ (LinearMap.range g).comap D.subtype) :=
 let _:=Submodule.addCommGroup C;let _:=Submodule.module C;let _:=Submodule.addCommGroup D
 let _:=Submodule.module D;Quotient.equiv _ _ (.ofEq C D c) (by subst c e;exact Submodule.map_id _)
private noncomputable def bX (hb : b none = 1) (n : ℕ) :
 @FreeRes.hom (cO k F) F _ _ (dJ k F).toModule (e4 b hb) F _ (dJ k F) n≃ₗ[F] NormHH b n:=
 let _:=dJ k F;qEq (jd b hb n) (match n with | 0=>rfl | _+1=>z4 ker (jd b hb _))
end
section
variable {k K L ιK ιL : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
 [Algebra K L] [IsScalarTower k K L]
private lemma jB {p} [CharP k p] :CharP (cO k L) p:=
 charP_of_injective_algebraMap (fun _ _ h=>(dq k L).injective<|by simpa[hY]using z4 (lmul' k) h) p
private lemma f2 :∀(Q:@FreeRes (cO k L) L _ _ (dJ k L).toModule) (b:Basis (Option ιL) k L),
 b none=1->let _:=dJ k L;∀{n m},Finite L (Q.hom L n)/\dz L (Q.hom L n)<=m->
 Finite L (NormHH b n)/\dz L (NormHH b n)<=m:=fun Q b h {_ _} ⟨_,r⟩=>
 let _:=dJ k L;let e:=(Q.homEquiv (e4 b h) _ _).trans (bX b h _)
 ⟨.equiv e,e.symm.finrank_eq.trans_le r⟩
private noncomputable def er :cO k K→+*cO k L:=
 let g:=toAlgHom k K L;(Algebra.TensorProduct.map g g).toRingHom
private noncomputable def d6 :cO k L→+*cO K L:=
 let g (f:L→ₐ[K]cO K L):=f.restrictScalars k
 (lift (g includeLeft) (g includeRight) fun _ _=> .all ..).toRingHom
variable (K) in
private lemma gW :∀(y:L) (p:L[X]),lmul' K (aeval ((1:L)⊗ₜ[K]y) p)=p.eval y:=fun _ p=>
 p.induction_on (by simp) (fun _ _ a b=>by simp[a,b]) fun _ _ h=>by
  rw[pow_succ,<-gT,dZ,dZ,h];simp[gT]
section
variable (k K L)
private noncomputable abbrev iB:=(@er k K L _ _ _ _ _ _ _).toAlgebra
private noncomputable abbrev h4:=(@d6 k K L _ _ _ _ _ _ _).toAlgebra.toModule
end
private noncomputable def g0 :@LinearMap _ _ _ _ (.id _) (cO K L) L _ _ (h4 k K L) (dJ k
 L).toModule:=
 let _:=dJ k L;let _:=h4 k K L
 ⟨⟨lmul' K,c7 _⟩,fun r s=>show lmul' K (d6 r*s)=lmul' k r*lmul' K s from(dZ ..).trans<|z4 (·*_)<|
  TensorProduct.inductionOn r
   (fun _ _=>by simp[d6]) fun _ _ a b=>by simp[c7,a,b]⟩
section
variable (L)
private noncomputable def gj :∀(b:Basis (Option ιK) k K),b none=1-> @FreeRes (cO k L) (cO K L) _
 _ (h4 k K L):=fun b o=>
 let E:=cO k K;let R:=cO k L;let S:=cO K L;let d:=Basis.ofVectorSpace K L
 let _:=dJ k K;let N:=iB k K L;let J:=(d6 (k:=k)).toAlgebra
 let M:=((d6 (k:=k)).comp (er (K:=K))).toAlgebra;let _:=M.toModule
 have:=@gS E R S _ _ _ N J M rfl;let _:=N;let _:=J
  let H:=d.repr.restrictScalars k;let e:=(TensorProduct.congr H H).trans (finsuppTensorFinsupp k k K
   K _ _)
  let p:(_×_→₀E)→ₗ[E]R:=fB E fun i=>d i.1⊗ₜd i.2
  have G w:e (p w)=w:=induction_linear w (by simp) (fun _ _ a c=>by simp[a,c]) fun i r=>
   TensorProduct.inductionOn r (fun a c=>by
    rw[<-gZ i (a⊗ₜ[k]c),cS,d9,el];change e (er (a⊗ₜc)*_)=_
    simp[er,<-gU,e,H,smul_single,finsuppTensorFinsupp_single]) fun _ _ u v=>by
     simp[single_add,u,v]
  let T:=TensorProduct E R K;let j:=dq K L
  have C r:(j (lmul' k r)⊗ₜ[K]1:S)=d6 (er r):=TensorProduct.inductionOn r (fun x y=>by
   simp[j,d6,er,fv (j x)])
    fun _ _ u v=>by simp[add_tmul,u,v]
  let f:T→ₐ[R]S:=lift (Algebra.ofId R S) ⟨includeLeftRingHom.comp j,C⟩ fun _ _=> .all ..
  have A r:(er r⊗ₜ[E](1:K):T)=1⊗ₜlmul' k r:=by
   have h:=smul_tmul (R:=E) r (1:R) (1:K);simp only[gU,eX]at h;exact h
  let q:S→+*T:=
   let I:=(includeRight:K→ₐ[E]T).toRingHom.toAlgebra;have:=@gS K K T _ _ _ _ I I rfl
   let F (g:L→ₐ[k]R) (c:K->E) (h:∀a,g (j a)=er (c a)/\lmul' k (c a)=a):L→ₐ[K]T:=
    ⟨includeLeftRingHom.comp g.toRingHom,fun a=>by change g _⊗ₜ1=_;rw[(h a).1,A,(h a).2];rfl⟩
   (lift (F includeLeft (·⊗ₜ1) fun _=>⟨by simp[er];rfl,eX _⟩) (F includeRight (1⊗ₜ·) fun _=>⟨by
    simp[er];rfl,eW _⟩) fun _ _=> .all ..).toRingHom
  have B x y:q (x⊗ₜy)=(x⊗ₜy:R)⊗ₜ1:=show((x⊗ₜ[k]1:R)⊗ₜ[E](1:K))*((1⊗ₜy)⊗ₜ1)=_ by simp
 have D r c:f.toLinearMap (r⊗ₜc)=d6 r*(j c⊗ₜ1):=show f _=_ from lift_tmul ..
 (e4 b o).baseChange (.ofRepr (.symm<| .ofBijective p ⟨LeftInverse.injective G,fun _=>⟨_,
  e.injective (G _)⟩⟩)) (.ofBijective f.toLinearMap<|bijective_iff_has_inverse.mpr ⟨q,fun t=>
  TensorProduct.inductionOn t (fun z c=>by
    rw[D,dZ,B,show q (d6 z)=z⊗ₜ1 from TensorProduct.inductionOn z
      (fun _ _=>by simp[B,d6]) fun _ _ u v=>by simp[add_tmul,u,v],
     show(j c⊗ₜ[k]1:R)⊗ₜ[E](1:K)=er (c⊗ₜ1)⊗ₜ1 by simp[j,er],A,e9];simp)
    fun _ _ u v=>by rw[c7,c7,u,v],
   fun s=>TensorProduct.inductionOn s
    (fun _ _=>by simp[B,D,d6,<-one_def]) fun _ _ u v=>by rw[c7,c7,u,v]⟩)
private lemma iT :∀(b:Basis (Option ιK) k K) (o:b none=1),
 let _:=dJ k L;let _:=h4 k K L;let P:=gj L b o
 (∀n [Finite K (NormHH b n)],Finite L (P.hom L n)/\dz L (P.hom L n)=dz K (NormHH b n)) /\∀{A:Type
  u} n (c:Basis A K (NormHH b n)) (z:A->_) (B:∀t,z t∈normCycles b n),(∀t,c t=mkQ _ ⟨z t,B
  t⟩)->∃(h:∀t,(eu K L (z t):P.idx n→₀L)∈P.cyc L n) (d:Basis A L (P.hom L n)),∀t,d t=mkQ _ ⟨_,h t⟩:=
  fun b o=>by
 let d:=Basis.ofVectorSpace K L;let P:=gj L b o;let T:=iB k K L;let _:=dJ k L;let _:=h4 k K L
 let q:=normDiff b;let p {r}:NormChain b r→ₗ[K]_:=eu K L;have D m:P.bdry L m=ad (q m):=by
  let O:=((dq K L).comp (lmul' k (S:=K)).toRingHom).toAlgebra
  have:=@gS _ _ _ _ _ _ T (dJ k L) O<|RingHom.ext fun r=>
   TensorProduct.inductionOn r (fun _ _=>dZ (dq K L) ..) fun _ _ u v=>by simp[u,v]
  have:=@gS _ K L _ _ _ (dJ k K) _ O rfl
  let _:=dJ k K;exact(gi _).trans<|(gi (F:=K) _).symm.trans<|z4 ad (jd b o m)
 have g {A} n (c:Basis A K (NormHH b n)) (z:A->_) (B:∀t,z t∈normCycles b n) (M:∀t,c t=mkQ _ ⟨z t,B
  t⟩):∃(h:∀t,p (z t)∈P.cyc L n) (v:Basis A L (P.hom L n)),∀t,v t=mkQ _ ⟨_,h t⟩:=by
  let V {r} j:(P.idx r→₀L)→ₗ[K]_:=gY (d.coord j);have H {y}(h:y∈normCycles b n):p y∈P.cyc L n:=by
   cases n;exacts[trivial,(bM (D _) _).trans<|(bM (ft _) y).trans<|(z4 p h).trans (cj _)]
  refine⟨fun t=>H (B t), .mk (linearIndependent_iff'.mpr fun I a N i R=> ?_) (fun w _=> ?_),
   Basis.mk_apply _ _⟩
  · simp_rw[<-cS,<-dS]at N;have⟨w,F⟩:=hh.mp N
    refine d.repr.injective<|fE fun j=>(linearIndependent_iff'.mp c.linearIndependent I (fun t=>
     d.repr (a t) j) ?_ i R).trans (by simp)
    simp_rw[M,<-cS,<-dS];exact hh.mpr ⟨V j w,(iR d (q n) j w).symm.trans ((z4 (V j) ((bM (D
     n) w).symm.trans F)).trans (fE fun(_:Fin n->ιK)=>by
      simp only[p,f9,dS,cS,coe_subtype,ij];erw[gJ,gJ]
      exact sum_congr rfl fun t _=>by
       erw[eI,g6,eI]
       · rw[smul_eq_mul,Basis.coord_apply,fv (a t),<-gU,cS,g6,smul_eq_mul,fv];rfl
       · exact cj _))⟩
  · obtain⟨⟨x,J⟩,rfl⟩:=mkQ_surjective _ w
    have E j:V j x∈normCycles b n:=by
     cases n;exacts[trivial,(iR d _ j x).symm.trans<|(z4 _ ((bM (D _) x).symm.trans J)).trans
      (cj _)]
    have⟨s,Q⟩:=jo d x;let u:=P.bdr L n;let m:=u.mkQ
    rw[show(⟨x,J⟩:P.cyc L n)=∑j∈s,d j•⟨p _,H (E j)⟩from gy (Q.symm.trans (by simp only[fx];rfl)),
     dS]
    refine sum_mem fun j _=>cS m (d j) _▸smul_mem _ _ ?_
    let y:=(normBoundaries b n).mkQ ⟨_,E j⟩;let r:=c.repr y;have G:=c.linearCombination_repr y;
     rw[linearCombination_apply,Finsupp.sum]at G;simp_rw[M,<-cS,<-dS]at G
    have⟨w,F⟩:=(fo _).mp G
    exact(show m ⟨_,H (E j)⟩=∑t∈r.support,dq K L (r t)•m ⟨_,H (B t)⟩by
     simp_rw[<-cS,<-dS];exact((fo u).mpr ⟨p w,(bM (D n) _).trans<|(bM (ft _) w).trans<|(z4 p
      F).trans<|
       by
        simp only[dU,dS];exact dK (·-·) (sum_congr rfl fun _ _=>(p.map_smul ..).trans
         (IsScalarTower.algebraMap_smul L ..).symm) rfl⟩).symm)
     ▸sum_mem fun t _=>smul_mem _ _ (subset_span ⟨t,rfl⟩)
 exact⟨fun n {_}=>by
  let c:=Basis.ofVectorSpace K (NormHH b n);choose z B using fun t=>mkQ_surjective _ (c t)
  have⟨_,v,_⟩:=g n c _ (fun t=>(z t).2) fun t=>(B t).symm;have:=Finite.finite_basis c;
   exact⟨.of_basis v,(iz v).trans (iz c).symm⟩,g⟩
end
private lemma cy [FiniteDimensional K L] [Algebra.IsSeparable K L]
 (bK : Basis (Option ιK) k K) (hbK : bK none = 1) (bL : Basis (Option ιL) k L) (hbL : bL none = 1)
 (n : ℕ) [Finite K (NormHH bK n)] :
 Finite L (NormHH bL n)/\dz L (NormHH bL n)<=dz K (NormHH bK n):=by
 have⟨x,H⟩:=Field.exists_primitive_element K L;let f:=(minpoly K x).map (dq K L)
 have A:f.IsRoot x:=by simp[f,IsRoot,eval_map,<-aeval_def,minpoly.aeval]
 have⟨g,B⟩:=dvd_iff_isRoot.mpr A
 have I:g.eval x≠0:=fun J=>
  let⟨_,_,w⟩:f.Separable:=Separable.map (Algebra.IsSeparable.isSeparable K x)
  by
   have e:=z4 (Polynomial.eval x) w;rw[eval_add,eval_mul,eval_mul,A,(show f.derivative.eval x=0 by
    simpa[J]using z4 (fun q=>q.derivative.eval x) B)]at e;simp at e
 let S:=cO K L;let p:L[X]→ₐ[L]S:=aeval (1⊗ₜx);let s:=(g.eval x)⁻¹•p g;let d y:S:=y⊗ₜ1;let c y:S:=
  1⊗ₜy
 have D y:c y*s=d y*s:=(show ⊤ <=({
   carrier:={y | c y*s=d y*s}
   add_mem':=fun _ _=>by simp_all[c,d,tmul_add,add_tmul,add_mul]
   mul_mem':=fun{y z} a b=>show c _*s=_ by
    dsimp only[c,d]at*;rw[<-eW (1:L),<-e9,gT,b,fO,a,<-gT,e9,eX,fv z]
   algebraMap_mem':=fun _=>by simp[c,d,hY,tmul_smul,smul_tmul']}:Subalgebra K L)by
  rw[<-IntermediateField.top_toSubalgebra,<-H,
   IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr<|fU.mp<|by
   rw[<-sub_mul,mul_smul_comm,show _-d x=p (X-C x)by simp[p,d];rfl,
    <-dZ,<-B,aeval_map_algebraMap,<-includeRight_apply
     (R:=K),aeval_algHom_apply,minpoly.aeval,cj,smul_zero])) ⟨⟩
 let _:=dJ k L;let _:=h4 k K L;let Q:=e4 bL hbL;let P:=gj L bK hbK
 have⟨_,G⟩:=(iT L bK hbK).1 n;have a:=gk Q P ⟨⟨(d ·*s),fun _ _=>by
  simp[d,add_tmul,add_mul]⟩,fun r y=>
  TensorProduct.inductionOn r (fun u v=>by
   change d (u*v*y)*s=d u*c v*(d y*s);rw[gT (d u),fO (c v),D v,<-gT,<-gT];dsimp only[d];rw[e9,
    eX,e9,eX,mul_right_comm u v y])
   fun _ _ a b=>by simp only[d,add_smul,add_tmul,add_mul,c7];exact dK (·+·) a b⟩
 have b:=gk P Q g0
 exact f2 Q bL hbL<|(f3 (fX P Q b.2 n) (RightInverse.surjective<|bM<|iG Q P a.2 b.2 (fu
  fun z=>(bM b.1 _).trans ((z4 (g0 (k:=k)) (bM a.1 z)).trans<|show lmul' K (d (Q.ε z)*s)=Q.ε z
  by
    simp[d,s,p,gU,gW K,show lmul' K (dq L S _)=_ from eX _,inv_mul_cancel₀ I])) n)).imp_right
  (·.trans_eq G)
private lemma cD [algR : Algebra k (RatFunc K)]
 (halg : ∀ x : k, @algebraMap k (RatFunc K) _ _ algR x = dq K (RatFunc K) (dq k K x))
 (bK : Basis (Option ιK) k K) (hbK : bK none = 1) (bL : Basis (Option ιL) k (RatFunc K))
 (hbL : bL none = 1) :
 (∀[Finite K (NormHH bK 0)],Finite (RatFunc K) (NormHH bL 0)/\ dz (RatFunc K) (NormHH bL 0)<=dz K
  (NormHH bK 0))/\
 (∀(n:ℕ)[Finite K (NormHH bK (n+1))][Finite K (NormHH bK n)],Finite (RatFunc K) (NormHH bL (n+
  1))/\dz (RatFunc K) (NormHH bL (n+1))<=dz K (NormHH bK (n+1))+dz K (NormHH bK n)):=by
 let L:=RatFunc K;have:@IsScalarTower k K L _ _ algR.toSMul:=@of_algebraMap_eq _ _ _ _ _ _ _ _ _
  halg
 let S:=cO K L;let f:L[X]→ₐ[L]S:=aeval (1⊗ₜRatFunc.X)
 let w:=f (X-C RatFunc.X);let d q:S:=1⊗ₜdq K[X] L q
 have J:=IsFractionRing.injective K[X] L;have T u:dq L S u=u⊗ₜ1:=rfl;have Q:Injective f:=by
  have⟨g,U⟩:=(toAlgHom K K[X] L).toLinearMap.exists_leftInverse_of_injective (ker_eq_bot.mpr J)
  let c n:S→ₗ[K]L:=(TensorProduct.rid K L).toLinearMap∘ₗ(lcoeff K n∘ₗg).lTensor L
  have V n p:c n (f p)=p.coeff n:=p.induction_on' (fun _ _ u v=>by simp[u,v]) fun i x=>by
   rw[<-C_mul_X_pow_eq_monomial,dZ,map_pow,aeval_C,aeval_X,T,tmul_pow,e9,one_pow,eX,eW,
    <-RatFunc.algebraMap_X,<-map_pow]
   exact show(g _).coeff n•x=_ by erw[bM U (X^i)];simp[coeff_X_pow]
  exact fun _ _ h=>Polynomial.ext fun n=>by simpa[V]using z4 (c n) h
 let G q:S:=1⊗ₜ(dq K[X] L q)⁻¹;have I {q}(h:q≠0):d q*G q=1:=by
  rw[e9,eW,mul_inv_cancel₀ ((map_ne_zero_iff _ J).mpr h),one_def]
 let m (q:K[X]):=q.map (dq K L);have M q:d q=f (m q):=by
  rw[aeval_map_algebraMap,<-RatFunc.algebraMap_X,<-includeRight_apply (R:=K),aeval_algHom_apply,
   aeval_algebraMap_apply,aeval_X_left_apply];rfl
 have N s:∃q≠0,∃p,d q*s=f p:=TensorProduct.inductionOn s (fun a y=>
   let⟨⟨r,q,h⟩,e⟩:=IsLocalization.mk'_surjective (nonZeroDivisors K[X]) y
   ⟨q,nonZeroDivisors.ne_zero h,C a*m r,by
    rw[dZ,<-M,aeval_C,T];dsimp only[d];rw[e9,e9,eW,eW,eX,<-e];exact z4 (a⊗ₜ[K] ·)
     (IsLocalization.mk'_spec' L r ⟨q,h⟩)⟩)
  fun _ _ ⟨q,a,p,e⟩ ⟨v,b,u,g⟩=>⟨q*v,mul_ne_zero a b,m v*p+m q*u,
   by rw[show d (q*v)=d q*d v by dsimp only[d];rw[dZ,e9,eW],c7,dZ,dZ,<-M,<-M,<-e,<-g];ring⟩
 have H {q}(h:q≠0){x y}(e:d q*x=d q*y):x=y:=by simpa[<-gT,fv _ (d q),I h]using z4 (G q*·) e
 let _:=dJ k L;let _:=h4 k K L;have A:=(iT L bK hbK).1;let P:=gj L bK hbK
 let t:S→ₗ[cO k L]S:=⟨⟨(w*·),mul_add w⟩,fun r=>fO w (d6 r)⟩
 let C:=P.cone t (fun a b h=>fU.mp<|let⟨q,E,p,D⟩:=N (a-b);H E<|by
   rw[mul_zero,D,<-cj f];exact z4 f (mul_left_cancel₀ (X_sub_C_ne_zero _)<|Q<|by
    rw[dZ,<-D,fO,mul_sub,show w*a=w*b from h,sub_self,mul_zero,mul_zero,cj]))
  g0 (fun x=>⟨x⊗ₜ1,eX x⟩) fun s=>⟨fun h=>let⟨q,E,p,D⟩:=N s
    let⟨r,T⟩:=dvd_iff_isRoot.mpr (show p.eval RatFunc.X=0 by
     rw[<-gW K,<-D,dZ,show lmul' K s=0 from h,mul_zero])
    ⟨G q*f r,(fO ..).trans<|H E<|by rw[<-gT,I E,eW,D,T,dZ]⟩,
   fun⟨_,e⟩=>e▸show lmul' K (w*_)=0 by rw[dZ,gW K];simp⟩
 let l:=f6 P P t;let i:=P.bdry L;let c:=C.bdry L
 have O z:c 0 z=i 0 (cg z)+ad (l 0) (bl z):=bM ((hU ..).trans<|dK (·+·) ((d3 ..).trans (z4
  _ gO.1.1)) ((d3 ..).trans (z4 _ gO.1.2))) z
 have B m z:cg (c (m+1) z)=i (m+1) (cg z)+ad (l (m+1)) (bl z)/\ bl (c (m+1) z)= -i m (bl
  z):=(bM ((gO.2 _ _).trans<|dK fe ((hU ..).trans<|dK (·+·) ((d3 ..).trans (z4 _ gO.1.1))
  (gK (l _))) (gK (P.d m))) z).symm▸gH _ _ z
 exact⟨fun{_}=>have:=(A 0).1;f2 C bL hbL ((f3 (mapQ (P.bdr L 0) (C.bdr L 0) .id fun _ ⟨a,s⟩=>
    ⟨dd a 0,(O _).trans<|by simp only[dB,cj,ek];exact s⟩) (ind fun x=>⟨mkQ _ x,rfl⟩)).imp_right
   (·.trans_eq (A 0).2)),
  fun m {_}{_}=>have:=(A (m+1)).1;have:=(A m).1
   f2 C bL hbL ((jJ P P C m cg bl (fun x a b=>by
     have h:ad (l m) (bl x)=0:=(z4 _ b).trans (cj _)
     cases m;exacts[(ek (i 0 _)).symm.trans<|(z4 (_+·) h.symm).trans<|(O x).symm.trans a,
      (ek (i _ _)).symm.trans<|(z4 (_+·) h.symm).trans<|(B _ x).1.symm.trans<|(z4 cg a).trans
       (cj _)])
    (fun x a=>by
     cases m;exacts[trivial,neg_eq_zero.mp<|(B _ x).2.symm.trans<|(z4 bl a).trans (cj _)])
    (fun x u b e=>⟨dd u 0,gQ ((B m _).1.trans<|by simp only[dB,cj,ek];exact e) ((B m
     _).2.trans<|by simp only[dB,cj,neg_zero];exact b.symm)⟩)
    fun v=>⟨dd 0 (-v),(B m _).2.trans<|by simp[i,dB]⟩).imp_right (·.trans_eq (by
     rw[(A _).2,(A m).2])))⟩
private noncomputable abbrev jc (α : Type u) :LinearOrder α:=
 let r:=WellOrderingRel (α:=α);let _:=Classical.decRel r;linearOrderOfSTO r
private noncomputable abbrev cZ {α : Type u} (j₀ : α) :LinearOrder α:=
 let _:=Classical.decEq α;let T:={x // x≠j₀};let _:=jc T
 .lift' (fun x=>if h:x=j₀ then(⊥ :WithBot T)else .some ⟨x,h⟩)
  fun _ _ h=>by dsimp only at h;split_ifs at h <;> simp_all[T]
private lemma kP :∀(b:Basis (Option ιK) k K),b none=1->∀a,
 let S r:=ad (F:=cO k K) (fJ b a r);let w:cO k K:=a⊗ₜ1-1⊗ₜa
   (∀r,S (r+1)∘ₗS r=0)/\dY b 0∘ₗS 0=w• .id/\ (∀r,dY b (r+1)∘ₗS (r+1)+S r∘ₗdY b r=w• .id)/\∀r,
    ad (fJ b a r)=(eV b (add_comm 1 r)).toLinearMap∘ₗnormShuf b 1 r (normChainGen b 1 1
    ![a]):=by
 intro b f a S t;let E:=cO k K;let _:=dJ k K;have c:=jE b f;let d:=dY b;let o:=h6 b
 let j {r}:=(eu k E:((Fin r->ιK)→₀k)→ₗ[k]_)
 let B {r}(q:E):((Fin r->ιK)→₀E)→ₗ[k]_:=⟨⟨(q• ·),smul_add q⟩,fun _ _=>fE fun _=>mul_smul_comm ..⟩
 have O {r}(x:(Fin r->ιK)→₀E):(1:E)•x=x:=fE fun _=>eW _
 have A {r} u:S r (ca u 1)=j (fJ b a r (ca u 1)):=by dsimp only[S,ad];rw[d9,O];rfl
 have N:=jK b f;have P {r} y w:o (r+1) (S r ((1⊗ₜ[k]y:E)• @j r w))=0:=by
  rw[cS,show S r (j w)=j (fJ b a r w)from bM (ft _) w];exact bM (cV fun x=>(by
   simp[B,j]:_=o _ (ca x (1⊗ₜy))).trans (by rw[gL,N];simp):o _∘ₗB _∘ₗj=0) _
 have M {r}(u:Fin r->_):o r (single u t)=j (fZ (dr · u) (fK b a)):=by
  rw[single_sub,dU];ext;simp[o,gL,N,j,hY,<-one_def]
 have H m w:S (m+1) (j w)=o (m+1) (t•j w-S m (d m (j w))):=bM (show fT k (S _)∘ₗj=o _∘ₗ(B t-fT k
  (S m∘ₗd m))∘ₗj from cV fun u=>by
   change S _ (j _)=o _ (t•j _-S m (dY b m (j _)));rw[show j (ca u 1)=ca u 1 by
    simp[j],gZ,A,fJ,d9,el,dY,d9,O]
   simp only[dU,M,gu,eW,
    show ∀w,ed b m 1 w=(1⊗ₜ[k]1:E)•j (piFinsupp (fK b<|w ·))from fun _=>by
     ext;simp[ed,j,hY,<-one_def],
    show ew (b<|some<|u ·)=(b<|some<|ew u ·)from rfl,show initTuple (b<|some<|u
     ·)=(b<|some<|initTuple u ·)from rfl,fW,show ∀y (w:Fin m->ιK),ca w (1⊗ₜ[k]y:E)=(1⊗ₜ[k]y:E)•j
      (ca w 1)by simp[j],
    c7,dS,map_zsmul,P,zsmul_zero,sum_const_zero,ek]
   dsimp only[ca];rw[<-gZ (ew u) (_⊗ₜ_),cS,A]
   exact z4 _ (bM (show j∘ₗgx k k (dr (u 0))=o _∘ₗB _∘ₗj from cV fun x=>(by
    simp[j]:_=ca (dr (u 0) x) (1:E)).trans<|(by
    rw[gL,gh];ext;simp[<-one_def]:o _ (ca x (b (some (u 0))⊗ₜ1))=_).symm.trans (by
    simp[B,j,hY])) _)) w
 have I:d 0∘ₗS 0=t• .id:=cV fun u=>by
  have h:=c.1 (ca u t);rw[elim u elim0]at h ⊢;simpa[A,fJ,<-M,t]using h
 have O r:d (r+1)∘ₗS (r+1)+S r∘ₗd r=t• .id:=by
  have J m (h:∀y,d m (S m (d m y))=t•d m y):d _∘ₗS _+S m∘ₗd m=t• .id:=cV fun u=>add_eq_of_eq_sub<|
   by
    have e:=c.2 m (single u t-S m (d m (ca u 1)));rw[dU,dU,dU,h,<-gZ u t,cS (d m),sub_self,
     cj,ek,gZ]at e;simpa[show S _ (ca u 1)=_ by simpa[j]using H m (ca u 1)]using e
  exact Nat.rec (J 0 fun y=>bM I (d 0 y)) (fun m D=>J _ fun y=>by
   simpa[show d m (d _ y)=0 from ei (e4 b f) m y]using eq_sub_of_add_eq (bM D (d _ y))) r
 refine⟨fun r=> ?_,I,O,fun r=> ?_⟩
 · exact Nat.rec
    (cV fun u=>by
     rw[fq,A,H,<-A,show d 0 (S 0 _)=t•ca u 1 from bM I (ca u 1),cS,sub_self,cj];rfl)
    (fun m D=>cV fun u=>by
     rw[fq,A,H,<-A,show d _ (S _ _)=t•ca u 1-S m _ from eq_sub_of_add_eq (bM (O m) (ca u 1)),dU
      (S _),cS,sub_sub_cancel,show S _ (S m _)=0 from bM D _,cj];rfl) r
 · let g:=normChainGen b 1 1 ![a];let p {s}:((Fin s->ιK)→₀k)→ₗ[k]_:=eu k K
   have G {s} u:ad (fJ b a s) (ca u 1)=p (fJ b a s (ca u 1)):=by rw[ad,d9 (R:=K),el];rfl
   have E:g=p (fZ (dr · elim0) (fK b a)):=fE fun o=>by
    conv_rhs=>rw[f9,eI,show o=dr (o 0) elim0 from funext (cases rfl (·.elim0)),gC fun _ _
     h=>congrFun h 0]
    simp[g,normChainGen,g4,hY]
   have L {s}(u:Fin s->_):p (fZ (dr · u) (fK b a))=(fB K fun i:Fin 1->ιK=>ca (@dr s (fun _=>
    ιK) (i 0) u) (1:K)) g:=E▸bM (f:=p∘ₗgx k k _) (g:=fT k (fB K _)∘ₗp∘ₗgx k k _) (cV fun _=>by
    simp[p]) _
   have F {s}{f g:Fin (s+1)->ιK} e h:ca f (1:K)=ca g 1:=z4 (ca · 1) (funext (cases e h))
   let T {x y}(h:x=y):=(eV b h).toLinearMap;let z s u:=T (add_comm 1 s)∘ₗ(normShuf b 1 s).flip u
   exact Nat.rec (cV fun u=>by
     rw[elim u elim0,G,fJ,d9,el,L]
     exact bM (g:=z 0 _) (cV fun _=>by
      dsimp only[z,T];rw[normShuf];simp only[normChainCast,fq,flip_apply,d9,el,
      LinearMap.id_apply,f7,domLCongr_single];exact F rfl (·.elim0)) g)
    (fun m D=>by
     let v:=normCons b
     have C {q} r (s:_=q) o x (y:NormChain b (0+1+m)):eV b r (eV b s (v (0+m+1) x (eV b o
      y)))=v (m+1) x (eV b (add_comm 1 m) y):=bM (f:=T r∘ₗT s∘ₗv _ x∘ₗT o) (g:=v _ x∘ₗT _) (cV
      fun _=>by
       dsimp only[T,v];simp only[normChainCast,normCons,fq,d9,el,f7,domLCongr_single];exact F
        rfl fun _=>rfl) y
     exact cV fun u=>by
      rw[G,fJ,d9,el,dU,L,show p (fZ _ _)=v _ (u 0) (p _)from bM (f:=p∘ₗgx k k _) (g:=fT k (v
       _ (u 0))∘ₗp) (cV fun _=>by simp[p,v,normCons]) _,<-G,bM D,sub_eq_iff_eq_add]
      exact bM (g:=z _ (ca u 1)+v _ (u 0)∘ₗz m (ca (ew u) 1)) (cV fun i=>by
       dsimp only[z,T,v];simp only[fq,LinearMap.add_apply,flip_apply,f7];rw[normShuf,d9,el,
        d9,el,d9,el,c7,c7,map_zsmul,map_zsmul,C,normShuf];simp only[v,normChainCast,normCons,
        d9,el,f7,domLCongr_single,zero_add,pow_one,neg_smul,neg_add_cancel_right];exact F rfl
        fun _=>rfl) g) r
private lemma kx :∀{p}[Fact p.Prime][CharP K p](o:L) (b:Basis (Fin p) K L),
 (∀i,b i=o^i.1)->∀a,o^p=dq K L a->let x:cO k L:=o⊗ₜ1-1⊗ₜo
  (∀s,lmul' K s=0↔∃v,d6 x*v=s)/\ ∀m≤p,∀s:cO K L,d6 (x^m)*s=0->∃u,d6 (x^(p-m))*u=s:=
 fun{p j _} o b g a A=>by
 intro x;let S:=cO K L;let r:L[X]→ₐ[L]S:=aeval (1⊗ₜo);let w:=X-C o;let q:=w^p
 have F:r w=1⊗ₜo-o⊗ₜ1:=by simp[r,w];rfl
 have D:d6 (K:=K) x= -r w:=by simp[d6,x,F]
 have:CharP S p:=jB;have:=j.out.pos
 have B:Surjective r:=fun s=>TensorProduct.inductionOn s (fun u z=>⟨∑i,C (u*dq K L (b.repr z
  i))*X^i.1,by
   have c y i:r (C y*X^i)=y⊗ₜ(o^i):=by
    rw[dZ,map_pow,aeval_C,aeval_X,tmul_pow];exact(e9 ..).trans (by simp)
   simp only[dS,c,fv u,<-gU,smul_tmul,<-g];rw[<-tmul_sum,b.sum_repr]⟩)
  fun _ _ ⟨f,c⟩ ⟨h,d⟩=>⟨f+h,by rw[c7,c,d]⟩
 let v:(Fin p->L)→ₗ[L]S:=Fintype.linearCombination L fun i=>r (X^i.1)
 have I:q.Monic:=(monic_X_sub_C o).pow p;have E:q.natDegree=p:=by simp[q,w]
 let u f:=f%ₘq;have H f:f%ₘq=∑i:Fin p,C ((u f).coeff i.1)*X^i.1:=by
  simpa[sum_range,<-C_mul_X_pow_eq_monomial]using(u f).as_sum_range' p ((natDegree_modByMonic_lt f I
   fun e=>by simp[e]at E;omega).trans_eq E)
 have U f:v (fun i=>(u f).coeff i.1)=r f:=by
  simp only[v,Fintype.linearCombination_apply,<-cS r,smul_eq_C_mul,<-dS]
  conv_rhs=>rw[<-modByMonic_add_div f q]
  rw[<-H,c7,dZ,show r q=0 by
   rw[map_pow,F,sub_pow_char,tmul_pow,tmul_pow,A];simp[hY,tmul_smul,smul_tmul'],
   zero_mul,ek]
 let c:=b.baseChange L;have:=Finite.of_basis c
 have N:Injective v:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank<|by
  rw[iz c];simp).2 fun s=>let⟨f,e⟩:=B s;⟨_,(U f).trans e⟩
 let y:= -w;have G m f:d6 (x^m)*r f=r (y^m*f):=by rw[map_pow,D,dZ,map_pow,fL]
 exact⟨fun s=>⟨fun h=>by
  obtain⟨f,rfl⟩:=B s;have⟨t,K⟩:=dvd_iff_isRoot.mpr (show f.eval o=0 by rwa[<-gW K]);exact⟨-r t,by
   rw[K,dZ,D,neg_mul_neg]⟩,
   fun⟨_,e⟩=>e▸by simp[D,F]⟩,
  fun m d s h=>by
   obtain⟨f,rfl⟩:=B s;rw[G,<-U,<-cj v]at h
   have⟨t,K⟩:=(mul_dvd_mul_iff_left (pow_ne_zero m (neg_ne_zero.mpr (X_sub_C_ne_zero o)))).mp (show
    y^m*y^(p-m)∣y^m*f by
     rw[<-pow_add,Nat.add_sub_of_le d,neg_pow,(isUnit_one.neg.pow p).mul_left_dvd,
      <-modByMonic_eq_zero_iff_dvd I,H];simp[congrFun (N h)])
   exact⟨r t,by rw[G,K]⟩⟩
private lemma cT {p : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP K p] [CharP L p]
 (θ : L) (bθ : Basis (Fin p) K L) (hbθ : ∀ i : Fin p, bθ i = θ ^ i.1) (a : K)
 (ha : θ ^ p = dq K L a) (bK : Basis (Option ιK) k K) (hbK : bK none = 1)
 (bL : Basis (Option ιL) k L) (hbL : bL none = 1) :
 (∀(n:ℕ),(∀r≤n,Finite K (NormHH bK r))->Finite L (NormHH bL n)/\ dz L (NormHH bL n)<= ∑q:Fin (n+1),
  dz K (NormHH bK (n-q.1)))/\
 (∀[Algebra (ZMod p) k][Algebra (ZMod p) K][IsScalarTower (ZMod p) k K] (A:AdaptedPBasis k K
  p)[_root_.Finite A.J][_root_.Finite A.I₁](j₀:A.J),A.sJ j₀=a-> (∀[LinearOrder A.J](r:ℕ),∃bas:Basis
  (ExtPolyIdx A.J A.I₁ r) K (NormHH bK r),∀q,bas q=thetaClass A bK hbK r q)->∀n:ℕ,Finite L (NormHH
  bL n)/\ dz L (NormHH bL n)<=Nat.card (ExtPolyIdx A.J A.I₁ n)):=by
 let R:=cO k L;let _:=iB k K L;let _:=dJ k L;let _:=h4 k K L
 let P:=gj L bK hbK;let v:=P.idx;have⟨A,o⟩:=iT L bK hbK;have I:=hp.out.pos
 have:IsScalarTower k (cO k K) R:= .of_algebraMap_eq fun _=>show _=er _ by simp[hY,er]
 have:CharP R p:=jB
 let x:R:=θ⊗ₜ1-1⊗ₜθ;let t:R:=er (a⊗ₜ1-1⊗ₜa);have W:x*x^(p-1)=t:=by
  rw[<-pow_succ',Nat.sub_add_cancel I,sub_pow_char,tmul_pow,tmul_pow,one_pow,ha];simp[t,er,dU]
 have⟨M,O,Q,d⟩:=kP bK hbK a;have⟨Y,G⟩:=kx (k:=k) θ bθ hbθ a ha
 have J:dq R L x=0:=show lmul' k x=0 by simp[x]
 let h:=fJ bK a;let B r:(v r→₀R)→ₗ[R]v (r+1)→₀R:=ad (R:=k) (F:=R) (h r);let y:=x^(p-1)
 have E r:=gi (F:=cO k K) (E:=R) (h r)
 have V' r z:ad (B r) (eu K L z)=eu K L (ad (h r) z):=(bM ((gi (h r)).trans (gi (F:=K)
  (h r)).symm) _).trans (bM (ft _) z)
 let T:=kY P B g0 W (fun r=>(dK (·∘ₗ·) (E _) (E r)).symm.trans (by rw[<-d3,M];exact jP))
  (fun u=>bM ((z4 (_∘ₗ·) (E 0).symm).trans (by rw[<-d3,O,f1,g7];rfl:_=t•LinearMap.id)) u) (fun
  r e=>bM ((dK (·+·) (z4 (_∘ₗ·) (E _).symm) (z4 (·∘ₗ_) (E r).symm)).trans (show ad (dY bK _)∘ₗ
  _+_∘ₗad (dY bK r)=t• .id by rw[<-d3,<-d3,<-hU,Q,f1,g7];rfl)) e) (fun z=>⟨z⊗ₜ1,eX z⟩) Y
  (fun s h=>G 1 I s (by rwa[pow_one]))
  fun s h=>let⟨u,e⟩:=G (p-1) (by omega) s h;⟨u,by rwa[Nat.sub_sub_self I,pow_one]at e⟩
 have H:dq R L y=0:=by rw[map_pow,J,zero_pow (by have:=hp.out.one_lt;omega)]
 have⟨Q,S⟩:=kN P B J H _ T.d_comp_d T.ε_comp_d T.ε_surj T.exact_zero T.exact_succ
 refine⟨fun n g=>f2 T bL hbL<|(Q n fun r h=>(@A r (g r h)).1).imp_right (·.trans_eq<|sum_congr rfl
  fun _ _=>(@A _ (g _ (by omega))).2),fun A _ _ j J C' n=> ?_⟩
 have B' y:(cZ j).le j y:=
  let _:=Classical.decEq A.J;let T:={x // x≠j};let _:=jc T
  show(if _:j=j then(⊥ :WithBot T)else _)<=_ by simp
 classical
 let _:=Fintype.ofFinite A.I₁;let _:=cZ j;let I:=ExtPolyIdx A.J A.I₁
 have _ r:_root_.Finite (I r):= .of_injective (fun q:I r=>(q.1.1,fun i=>(⟨q.1.2 i,by
  have:=q.2;rw[sum_fintype _ _ fun _=>rfl]at this
  have:=single_le_sum (f:=q.1.2) (fun _ _=>by omega) (mem_univ i);omega⟩:Fin (r+1)))) fun _ _ h=>
   gy<|Prod.ext (z4 (·.1) h)<|fE fun i=>z4 (·.1)<|congrFun (z4 (·.2) h) i
 let _ r:=Fintype.ofFinite (I r);let V r (a:I r):=j∈a.1.1;let U r:={a // ¬V r a}
 have c (a:I 0):¬V 0 a:=fun h:j∈a.1.1=>notMem_empty j (card_eq_zero.mp
  (Nat.eq_zero_of_add_eq_zero_right a.2)▸h)
 let k {x y}(h:x=y):=eV bK h;let s:=normShuf bK;let g:=normExtChain bK
 have E {a}(w:NormChain bK a):k rfl w=w:=by simp[k,normChainCast]
 have t {a d f}(u:a=d) (v:d=f) w:k v (k u w)=k (u.trans v) w:=by subst u v;exact E _
 have R {a d f e}(u:a=d) (v:f=e) w y:
  s d e (k u w) (k v y)=k (dK (·+·) u v) (s a f w y):=by subst u v;simp only[E]
 let f r:U r ≃ {a // V (r+1) a}:=⟨fun a=>⟨⟨(insert j a.1.1.1,a.1.1.2),by
    have:=a.1.2;have:=card_insert_of_notMem a.2;dsimp only at*;omega⟩,mem_insert_self ..⟩,
   fun a=>⟨⟨(a.1.1.1.erase j,a.1.1.2),by
    have:=a.1.2;have:=card_erase_add_one a.2;dsimp only at*;omega⟩,notMem_erase j _⟩,
   fun a=>gy<|gy<|Prod.ext (erase_insert a.2) rfl,fun a=>gy<|gy<|Prod.ext (insert_erase a.2)
    rfl⟩
 choose H b v using fun r=>o r _ _ (thetaCycle_mem_cycles A bK hbK r) (C' r).choose_spec
 let z r a:=eu K L (thetaCycle A bK r a)
 have D r (a:U r):ad (B r) (z r a.1)=z (r+1) (f r a).1:=(V' r _).trans<|z4 _<|by
  rw[bM (d r),<-J];let G:=a.1.1.1;let N:=insert j G;have c:=card_insert_of_notMem a.2
  let o:=G.orderEmbOfFin rfl;let F:=@orderEmbOfFin _ _ N
  have e:=N.orderEmbOfFin_unique (f:=dr j o) c (cases (mem_insert_self ..) fun _=>mem_insert_of_mem
   (orderEmbOfFin_mem ..))
   (cases (cases (by simp) fun i _=>lt_of_le_of_ne (B' _) fun e:j=o i=>a.2
    (e.symm▸orderEmbOfFin_mem G rfl i:j∈G))
    fun _=>cases (by simp) fun _ h=>o.strictMono (by simpa using h))
  dsimp only[thetaCycle];rw[fq,f7,<-E (normChainGen ..),R,t,<-normShuf_assoc,show normExtChain bK
   (f r a).1.1.1.card _=k ((add_comm 1 _).trans c.symm) (s 1 G.card _ (g G.card _))by
    have v m (e:m=_) h:g m (A.sJ<|F h ·)=k e.symm (g _ (A.sJ<|F c ·)):=by subst e;exact(E _).symm
    exact(v _ c rfl).trans<|by
     rw[show(A.sJ<|F c ·)=dr (A.sJ j) (A.sJ∘o)from funext (by rw[<-e];exact cases rfl fun _=>rfl)];
      exact t (add_comm 1 _) c.symm _,
   <-E (cartierDivProdList _ _ (f r a).1.1.2 _),R,t,t];rfl
 exact f2 T bL hbL (S V c f (fun r a=>⟨z r a,H r a⟩) b v D n)
end
end
section
open Finset Submodule Polynomial LinearMap Finsupp IntermediateField KaehlerDifferential Function
open Module (finrank Basis finBasis finrank_self finrank_zero_of_subsingleton)
open IsScalarTower (algebraMap_apply of_algebraMap_eq of_algebraMap_eq')
open Fintype (ofFinite card_coe card_congr)
open Nat (card_eq_fintype_card)
private abbrev b1 := @Module.Finite
private abbrev dI := @ImperfectionModule
private abbrev fz := @Module.finrank_eq_nat_card_basis
private abbrev dQ := @Derivation
private abbrev e5 := @ExtPolyIdx
private abbrev e3 := @exists_normBasis
private abbrev g9 := @mem_adjoin_simple_self
private abbrev il := @charP_of_injective_algebraMap
private abbrev g8 := @adjoin_simple_le_iff
private abbrev gN := @exists_adaptedPBasis
private noncomputable abbrev g5 := @adaptedKaehlerBasis
private noncomputable abbrev fR := @adaptedImperfBasis
private lemma fh (p : ℕ) [hp : Fact p.Prime] (A B : Type*) [CommSemiring A] [CommSemiring B]
    [algA : Algebra (ZMod p) A] [algB : Algebra (ZMod p) B] [algAB : Algebra A B] :
    @IsScalarTower (ZMod p) A B algA.toSMul algAB.toSMul algB.toSMul :=
 have := NeZero.mk hp.out.ne_zero; @of_algebraMap_eq' _ _ _ _ _ _ algA algAB algB (RingHom.ext
  fun r => by rw [← ZMod.natCast_zmod_val r, map_natCast, RingHom.comp_apply, map_natCast,
   map_natCast])
private lemma cn (p : ℕ) [hp : Fact p.Prime] (A B : Type*) [Ring A] [AddCommGroup B]
    [Module (ZMod p) A] [Module (ZMod p) B] [Module A B] : IsScalarTower (ZMod p) A B :=
 have := NeZero.mk hp.out.ne_zero; ⟨fun r _ _ => by
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_assoc]⟩
private lemma co {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
  (h : Module.Finite F (Module.Dual F V)) : Module.Finite F V := (Module.finite_dual_iff F).mp h
private lemma bU (J I₁ : Type u) [Finite J] [Finite I₁] (n : ℕ) :
    Finite (ExtPolyIdx J I₁ n) :=
 .of_injective (β := Finset J × (I₁ -> Fin (n + 1))) (fun q => (q.1.1, fun i => ⟨q.1.2 i, by
  have : _ + 2 * (_ : ℕ) = n := q.2; have : q.1.2 i ≤ q.1.2.sum fun _ m => m :=
   if h : q.1.2 i = 0 then by simp [h]
   else single_le_sum (f := q.1.2) (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr h)
  omega⟩)) fun _ _ h => Subtype.ext (Prod.ext (Prod.mk.inj h).1 (Finsupp.ext fun i =>
   Fin.mk.inj (congrFun (Prod.mk.inj h).2 i)))
private def cE (i k : ℕ) := ((univ : Finset (Fin i)).sym k).card
private def bT (j i n : ℕ) := ∑ k ∈ Finset.range (n / 2 + 1), j.choose (n - 2 * k) * cE i k
private lemma ep (j i : ℕ) : bT j i 0 = 1 ∧ (∀ m, bT 0 0 (m + 1) = 0) ∧
 (∀ m, bT (j + 1) i (m + 1) = bT j i (m + 1) + bT j i m) ∧ bT j i 1 = j ∧
 bT j i 2 = j.choose 2 + i ∧
 ∀ n, bT (j + 1) (i + 1) n = ∑ s : Fin (n + 1), bT j i (n - s.1) := by
 have S b m : cE (b + 1) m = ∑ r : Fin (m + 1), cE b (m - r.1) := by
  let s : Finset (Fin (b + 1)) := univ.map (Fin.succEmb b)
  have : insert 0 s = univ := ext fun x => Fin.cases (by simp) (by simp [s]) x
  have c t : (s.sym t).card = cE b t := by simp [s, sym_map, cE]
  rw [cE, ← this, ← card_coe]; exact (card_congr (symInsertEquiv
   (show (0 : Fin (b + 1)) ∉ s by simp [s]))).trans (by simp only [Fintype.card_sigma, card_coe, c])
 have u b : cE b 0 = 1 := by simp [cE]
 have R b k : cE (b + 1) (k + 1) = cE b (k + 1) + cE (b + 1) k := by
  rw [S, Fin.sum_univ_succ, S]; simp
 have z a b : bT a b 0 = 1 := by simp [bT, u]
 have o a b : bT a b 1 = a := by simp [bT, u]
 have L a b m : bT (a + 1) b (m + 1) = bT a b (m + 1) + bT a b m := by
  have g k : (a + 1).choose (m + 1 - 2 * k) * cE b k = a.choose (m + 1 - 2 * k) * cE b k +
    if k ∈ Finset.range (m / 2 + 1) then a.choose (m - 2 * k) * cE b k else 0 := by
   split_ifs with h <;> simp only [Finset.mem_range] at h
   · rw [show m + 1 - 2 * k = m - 2 * k + 1 by omega, Nat.choose_succ_succ, add_mul, add_comm]
   · simp [show m + 1 - 2 * k = 0 by omega]
  simp only [bT, g, sum_add_distrib, ← sum_filter, filter_mem_eq_inter]
  rw [inter_eq_right.mpr (range_mono (by omega))]
 have P a b t : bT a (b + 1) (t + 2) = bT a b (t + 2) + bT a (b + 1) t := by
  have e : (t + 2) / 2 = t / 2 + 1 := by omega
  conv_lhs => rw [bT, e, sum_range_succ']
  conv_rhs => rw [bT, e, sum_range_succ', bT]
  simp only [R, u, mul_add, sum_add_distrib]
  rw [sum_congr rfl fun k _ => congrArg (a.choose · * cE (b + 1) k)
   (show t + 2 - (2 * k + 2 * 1) = t - 2 * k by omega)]; omega
 refine ⟨z j i, fun _ => sum_eq_zero fun k _ => by cases k <;> simp [cE], L j i, o j i,
  by simp [bT, sum_range_succ, u, show cE i 1 = i from Nat.rec rfl (fun _ h => by
   rw [R, h, u]) i], fun n => ?_⟩
 rw [Fin.sum_univ_eq_sum_range fun s => bT j i (n - s)]
 induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | n
  · simp [z]
  · simp only [sum_range_succ, sum_range_zero, L, z, o]; omega
  · rw [sum_range_succ', sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, ← ih n (by omega)]; cases n with
    | zero => simp only [L, P, z, o]; rw [show 0 + 1 + 1 = 0 + 2 from rfl]; omega
    | succ m =>
     simp only [L, P]; rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 1 + 1 = m + 3 from rfl,
      show m + 1 + 2 = m + 3 from rfl]; omega
private lemma go (J I : Type u) [Finite J] [Finite I] (n : ℕ) :
 Nat.card (e5 J I n) = bT (Nat.card J) (Nat.card I) n := by
 classical
 let _ := ofFinite J; let _ := ofFinite I; let _ := @ofFinite _ (bU J I n)
 let f (u : I →₀ ℕ) := u.sum fun _ m => m
 let d k := ((Equiv.subtypeUnivEquiv (p := (· ∈ (univ : Finset (Fin _)).sym k)) (by simp)).trans
  (Sym.equivCongr (Fintype.equivFin I).symm)).trans (Sym.equivNatSum I k)
 let _ k : Fintype {u // f u = k} := .ofEquiv _ (d k)
 have c k : cE (Fintype.card I) k = Fintype.card {u // f u = k} :=
  (card_coe _).symm.trans (card_congr (d k))
 rw [bT, ← Fin.sum_univ_eq_sum_range fun k => (Nat.card J).choose (n - 2 * k) * cE _ k]
 simp only [card_eq_fintype_card, c, ← card_univ (α := J), ← card_powersetCard]
 simp only [← card_coe, ← Fintype.card_prod, ← Fintype.card_sigma]
 refine card_congr ⟨fun ⟨⟨T, u⟩, h⟩ => ⟨⟨f u, by change T.card + 2 * f u = n at h; omega⟩,
  ⟨T, mem_powersetCard.mpr ⟨subset_univ _, by dsimp only; change T.card + 2 * f u = n at h; omega⟩⟩,
  ⟨u, rfl⟩⟩, fun ⟨k, T, u⟩ => ⟨(T.1, u.1), ?_⟩, fun _ => rfl,
  fun ⟨⟨_, _⟩, _, _, h⟩ => by dsimp only at h; subst h; rfl⟩
 have := (mem_powersetCard.mp T.2).2; have := u.2; have := k.2; change T.1.card + 2 * f u.1 = n
 omega
section
variable {k L M : Type u} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M] [Algebra L M]
  [IsScalarTower k L M]
private lemma gb (h : b1 L (BarHH k L 1)) : b1 L Ω[L⁄k] :=
 let e := (AlternatingMap.ofSubsingleton (R := L) (M := Ω[L⁄k]) (N := L) (0 : Fin 1)).symm
 co (.of_surjective ((⟨⟨e, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : _ →ₗ[L] _).comp
  (barHHToAltForm k L 1)) (e.surjective.comp (a6 k L 1)))
private lemma ct {s : Type u} (b : Basis (Option s) k L) (o : b none = 1) (n : ℕ) :
 (b1 L (BarHH k L n) ↔ b1 L (NormHH b n)) ∧
  (b1 L (NormHH b n) -> finrank L (BarHH k L n) = finrank L (NormHH b n)) :=
 let e := barHHEquivDualNormHH b o n; ⟨⟨fun _ => co (.equiv e), fun _ => .equiv e.symm⟩,
  fun _ => e.finrank_eq.trans Subspace.dual_finrank_eq⟩
private lemma iu [b1 L M] [Algebra.IsSeparable L M] (n : ℕ) (h : b1 L (BarHH k L n)) :
 b1 M (BarHH k M n) ∧ finrank M (BarHH k M n) ≤ finrank L (BarHH k L n) := by
 obtain ⟨_, u, a⟩ := e3 k L; obtain ⟨_, v, b⟩ := e3 k M
 have g := (ct u a n).1.mp h; obtain ⟨f, r⟩ := cy u a v b n
 exact ⟨(ct v b n).1.mpr f, by rwa [(ct v b n).2 f, (ct u a n).2 g]⟩
private lemma jj [IsScalarTower k L (RatFunc L)] (n : ℕ) (h : ∀ r ≤ n, b1 L (BarHH k L r)) :
 b1 (RatFunc L) (BarHH k (RatFunc L) n) ∧ finrank (RatFunc L) (BarHH k (RatFunc L) n) ≤
  finrank L (BarHH k L n) + if n = 0 then 0 else finrank L (BarHH k L (n - 1)) := by
 obtain ⟨_, u, x⟩ := e3 k L; obtain ⟨_, v, y⟩ := e3 k (RatFunc L)
 have c := cD (algebraMap_apply k L _) u x v y
 have d r (e : r ≤ n) := (ct u x r).1.mp (h r e); cases n with
 | zero => have := d 0 le_rfl; exact ⟨(ct v y 0).1.mpr c.1.1,
   by rw [(ct v y 0).2 c.1.1, (ct u x 0).2 this]; exact c.1.2⟩
 | succ m => have a := d _ le_rfl; have b := d m m.le_succ; exact ⟨(ct v y _).1.mpr (c.2 m).1, by
   rw [if_neg m.succ_ne_zero, Nat.add_sub_cancel, (ct v y _).2 (c.2 m).1, (ct u x _).2 a,
    (ct u x m).2 b]; exact (c.2 m).2⟩
private lemma iA {x : M} (h : IsIntegral L x) (t : adjoin L ({x} : Set M) = ⊤) : b1 L M :=
 have := adjoin.finiteDimensional h; .equiv ((equivOfEq t).trans topEquiv).toLinearEquiv
private lemma kr {p : ℕ} [hp : Fact p.Prime] [CharP k p] [CharP L p] (a : L) (ha : D k L a ≠ 0) :
 ∃ (A : AdaptedPBasis k L p) (j : A.J), A.sJ j = a := by
 classical
 let o {I : Type u} (i : I) : {b : I →₀ ℕ // IsPExp p b} :=
  ⟨single i 1, fun q => by by_cases h : q = i <;> simp [h, hp.out.one_lt, hp.out.pos]⟩
 obtain ⟨A⟩ := gN k L p; let g := algebraMap k L ∘ A.b₀; let s := Set.range g
 have J : Injective g := fun i j e => not_not.mp fun h => by
  have := congrArg (·.1 (.inl i)) (A.fBasis.basis.injective (show A.fBasis.basis (o (.inl i)) =
   A.fBasis.basis (o (.inl j)) by simpa [A.fBasis.basis_apply, A.fBasis_val, o, aK,
    g] using e)); simp [o, h] at this
 let r : s ↪ A.I₀ ⊕ A.J := ⟨(.inl ·.2.choose), fun x y h =>
  Subtype.ext (x.2.choose_spec.symm.trans ((congrArg g (Sum.inl.inj h)).trans y.2.choose_spec))⟩
 have N : a ∉ pSpanSubmodule L p s := fun m => ha (span_induction (hx := m) (fun _ ⟨b, e⟩ => by
   rw [← e]; dsimp only [pMonom, Finsupp.prod]
   exact Finset.induction_on b.1.support (D k L).map_one_eq_zero fun x _ d h => by
    rcases x.2 with ⟨_, c⟩; simp [prod_insert d, h, Derivation.leibniz_pow, ← c, g]) (map_zero _)
  (fun _ _ _ _ u v => by simp [u, v]) fun ⟨_, u, d⟩ y _ h => by change D k L (_ * y) = 0; simp [
   ← d, show frobenius L p u = u ^ p from rfl, h, Derivation.leibniz_pow,
   ← Nat.cast_smul_eq_nsmul L p, CharP.cast_eq_zero])
 have P : IsPIndep L p s := by
  let e (b : {b : s →₀ ℕ // IsPExp p b}) : {b : A.I₀ ⊕ A.J →₀ ℕ // IsPExp p b} := ⟨b.1.embDomain r,
   fun q => if h : q ∈ Set.range r then let ⟨x, c⟩ := h; c ▸ (by simpa using b.2 x)
    else by simp [embDomain_of_notMem_range _ _ _ h, hp.out.pos]⟩
  have h : A.fBasis.basis ∘ e = fun b => pMonom Subtype.val b.1 := _root_.funext fun b => by
   simp only [comp_apply, A.fBasis.basis_apply, pMonom, prod_embDomain, A.fBasis_val, e, r]
   exact Finsupp.prod_congr fun x _ => congrArg (· ^ _) x.2.choose_spec
  rw [IsPIndep, ← h]; exact A.fBasis.basis.linearIndependent.comp e fun _ _ c =>
   Subtype.ext (embDomain_injective r (Subtype.mk.inj c))
 obtain ⟨t, u, v, w⟩ := aR (bP P N)
 exact ⟨⟨A.I₀, A.I₁, ↑(t \ s), A.b₀, A.b₁, Subtype.val, A.kBasis, b4 (b9 v w)
  (.ofBijective (Sum.elim (fun i => ⟨g i, u (.inr ⟨i, rfl⟩)⟩) fun j => ⟨j.1, j.2.1⟩)
   ⟨by rintro (i | i) (j | j) h; exacts [congrArg _ (J (Subtype.mk.inj h)),
       (j.2.2 ⟨i, Subtype.mk.inj h⟩).elim, (i.2.2 ⟨j, (Subtype.mk.inj h).symm⟩).elim,
       congrArg _ (Subtype.ext (Subtype.mk.inj h))],
    fun z => if h : z.1 ∈ s then ⟨.inl h.choose, Subtype.ext h.choose_spec⟩
     else ⟨.inr ⟨z.1, z.2, h⟩, rfl⟩⟩), A.kBasis_val, _root_.funext fun q => by cases q <;> rfl,
  A.k_in_b₀⟩, ⟨a, u (.inl rfl), fun h => N (subset_span ⟨o ⟨a, h⟩, by simp [o, aK]⟩)⟩,
  rfl⟩
private noncomputable def cQ (x : M) (q : dQ k L M × M) : L[X] →ₗ[k] M :=
 ⟨⟨fun P => (P.sum fun i c => q.1 c * x ^ i) + aeval x (derivative P) * q.2, fun _ _ => by
  simp [Polynomial.sum_add_index, add_mul]; abel⟩, fun r P => by
  dsimp only; rw [← algebraMap_smul L r P, Polynomial.sum_over_range'
   (h := fun _ => by rw [map_zero, zero_mul]) _ _ (Nat.lt_succ_of_le (natDegree_smul_le ..))]
  simp [Polynomial.sum_over_range, Finset.mul_sum, mul_add, Algebra.smul_def, mul_assoc,
   ← algebraMap_apply k L M]⟩
private lemma iL (x : M) (q : dQ k L M × M) : (∀ c, cQ x q (C c) = q.1 c) ∧
 cQ x q X = q.2 ∧ ∀ P Q, cQ x q (P * Q) = aeval x P * cQ x q Q + aeval x Q * cQ x q P :=
 have m i c : cQ x q (monomial i c) = q.1 c * x ^ i + aeval x (derivative (monomial i c)) * q.2
  := by simp [cQ]
 ⟨fun _ => by simp [cQ], by simp [cQ], fun P Q => Polynomial.induction_on' P
  (fun _ _ u v => by simp only [add_mul, map_add, u, v]; ring) fun _ _ =>
  Polynomial.induction_on' Q (fun _ _ u v => by simp only [mul_add, map_add, u, v]; ring)
   fun _ _ => by simp only [monomial_mul_monomial, m]; simp only [← monomial_mul_monomial,
    derivative_mul, map_add, map_mul, aeval_monomial, q.1.leibniz, pow_add, Algebra.smul_def]; ring⟩
private lemma gG [b1 L Ω[L⁄k]] : b1 M (dQ k L M) ∧ finrank M (dQ k L M) =
 finrank L Ω[L⁄k] := let e : dQ k L M ≃ₗ[M] _ := .trans (.symm { linearMapEquivDerivation k L
 with map_add' _ _ := rfl, map_smul' _ _ := rfl }) ((finBasis L Ω[L⁄k]).constr M (M' := M)).symm
 ⟨e.symm.finiteDimensional, e.finrank_eq.trans (Module.finrank_fin_fun M)⟩
private lemma fV [b1 L Ω[L⁄k]] [b1 M Ω[M⁄k]] {x : M} (i : IsIntegral L x)
 (t : adjoin L ({x} : Set M) = ⊤) : finrank L Ω[L⁄k] ≤ finrank M Ω[M⁄k] ∧ ((∀ q : dQ k L M × M,
  cQ x q (minpoly L x) = 0) -> finrank L Ω[L⁄k] + 1 ≤ finrank M Ω[M⁄k]) := by
 let g := minpoly L x; let v : dQ k L M × M →ₗ[M] M := ⟨⟨(cQ x · g), fun _ _ => by
  simp only [cQ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_def, Prod.fst_add, Prod.snd_add,
   Derivation.add_apply, add_mul, mul_add, sum_add_distrib]; abel⟩, fun _ _ => by
  simp only [cQ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.sum_def, Prod.smul_fst,
   Prod.smul_snd, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_assoc]
  rw [mul_left_comm (aeval x _)]; rfl⟩
 have s : Surjective (aeval x : L[X] →ₐ[L] M) := fun y =>
  show y ∈ (aeval x : L[X] →ₐ[L] M).range from Algebra.adjoin_singleton_eq_range_aeval L x ▸
   adjoin_simple_toSubalgebra_of_isAlgebraic i.isAlgebraic ▸
    show y ∈ (adjoin L _).toSubalgebra from t.symm ▸ trivial
 let F := (aeval x : L[X] →ₐ[L] M).toLinearMap.restrictScalars k
 have u : Surjective F := s; let e := F.quotKerEquivOfSurjective u
 have ⟨_, a⟩ := gG (k := k) (L := L) (M := M); have ⟨_, b⟩ := gG (k := k) (L := M) (M := M)
 have := (Submodule.finrank_mono (s := ker v) fun q o => by
  obtain ⟨c, d, l⟩ := iL x q; let f := F.ker.liftQ (cQ x q) fun P h => by
   obtain ⟨_, rfl⟩ := minpoly.dvd L x h; simp [l, g, show cQ x q g = 0 from o]
  have w P : f (e.symm (aeval x P)) = cQ x q P :=
   congrArg f (F.quotKerEquivOfSurjective_symm_apply u P)
  exact ⟨.mk' (f.comp e.symm.toLinearMap) fun y z => by
   obtain ⟨P, rfl⟩ := s y; obtain ⟨Q, rfl⟩ := s z; simpa [← map_mul, w] using l P Q,
   Prod.ext (Derivation.ext fun p => by
    change f (e.symm (algebraMap L M p)) = _; rw [← aeval_C x, w, c])
    (by change f (e.symm x) = _; rw [← aeval_X (R := L) x, w, d])⟩
  ).trans ((finrank_range_le (⟨⟨fun d => (d.compAlgebraMap L, d x), fun _ _ => rfl⟩,
   fun _ _ => rfl⟩ : dQ k M M →ₗ[M] _)).trans b.le)
 have r : finrank M (LinearMap.range v) + finrank M (ker v) = finrank L Ω[L⁄k] + 1 := by
  rw [finrank_range_add_finrank_ker, Module.finrank_prod, a, finrank_self]
 have := (Submodule.finrank_le (LinearMap.range v)).trans_eq (finrank_self M)
 exact ⟨by omega, fun h => by rw [show LinearMap.range v = ⊥ by
  simp [show v = 0 from LinearMap.ext h], _root_.finrank_bot] at r; omega⟩
private lemma je [b1 L Ω[L⁄k]] [b1 (RatFunc L) Ω[RatFunc L⁄k]] :
 finrank L Ω[L⁄k] + 1 ≤ finrank (RatFunc L) Ω[RatFunc L⁄k] := by
 let R := RatFunc L; have ⟨_, a⟩ := gG (k := k) (L := L) (M := R)
 have ⟨_, b⟩ := gG (k := k) (L := R) (M := R)
 have m P : algebraMap L[X] R P = aeval (RatFunc.X : R) P := DFunLike.congr_fun (algHom_ext
  (f := IsScalarTower.toAlgHom L L[X] R) (RatFunc.algebraMap_X.trans (aeval_X _).symm)) P
 simpa [a, b] using finrank_le_finrank_of_surjective
  (f := (⟨⟨fun d : dQ k R R => (d.compAlgebraMap L, d RatFunc.X), fun _ _ => rfl⟩,
   fun _ _ => rfl⟩ : _ →ₗ[R] dQ k L R × R)) fun q =>
   let ⟨c, e, l⟩ := iL (RatFunc.X : R) q
   let ⟨d, h⟩ := exF (k := k) (.mk' (cQ _ q) fun _ _ => by simp only [Algebra.smul_def, m, l])
   ⟨d, Prod.ext (Derivation.ext fun r => (h _).trans (c r)) ((h X).trans e)⟩
private lemma jM {S : Finset L} (c : S.card = 0) (a : adjoin k (S : Set L) = ⊤) (n : ℕ) :
 b1 L (BarHH k L n) ∧ finrank L (BarHH k L n) ≤ bT 0 0 n := by
 let P := PEmpty.{u + 1}; let b : Basis (Option P) k L := .mk ((linearIndependent_unique_iff
  (v := fun _ => (1 : L))).mpr one_ne_zero) fun x _ => by
   obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp (show x ∈ (⊥ : IntermediateField k L) by
    simpa [card_eq_zero.mp c] using (a.symm ▸ mem_top : x ∈ adjoin k (S : Set L)))
   rw [Algebra.algebraMap_eq_smul_one]; exact smul_mem _ r (subset_span ⟨none, rfl⟩)
 cases n with
 | zero =>
  have : Unique (Fin 0 -> P) := ⟨⟨(·.elim0)⟩, fun _ => _root_.funext (·.elim0)⟩
  have : b1 L (NormChain b 0) := .of_basis Finsupp.basisSingleOne
  have d := ct b (by simp [b]) 0; exact ⟨d.1.mpr inferInstance, (d.2 inferInstance).trans_le
   ((finrank_quotient_le _).trans ((Submodule.finrank_le _).trans
    (by simp [Module.finrank_eq_card_basis Finsupp.basisSingleOne, (ep 0 0).1])))⟩
 | succ m =>
  have : IsEmpty (Fin (m + 1) -> P) := ⟨fun f => (f 0).elim⟩
  have : Subsingleton (NormChain b (m + 1)) := inferInstance
  have : Subsingleton (NormHH b (m + 1)) := ⟨Quotient.ind₂ fun _ _ =>
   congrArg _ (Subsingleton.elim ..)⟩
  have := (barHHEquivDualNormHH b (by simp [b]) (m + 1)).subsingleton
  exact ⟨.of_basis (.empty (ι := P) _), by simp [finrank_zero_of_subsingleton]⟩
private lemma jL {c : ℕ} {S : Finset L} (d : S.card = c + 1) (t : adjoin k (S : Set L) = ⊤) :
 ∃ (K : IntermediateField k L) (T : Finset K), T.card = c ∧ adjoin k (T : Set K) = ⊤ ∧
  ((∃ a : L, IsAlgebraic K a ∧ adjoin K ({a} : Set L) = ⊤) ∨ ∃ _ : Algebra (RatFunc K) L,
   IsScalarTower k (RatFunc K) L ∧ adjoin (RatFunc K) ({(0 : L)} : Set L) = ⊤) := by
 classical
 obtain ⟨a, U, _, rfl, u⟩ := card_eq_succ.mp d; let K := adjoin k (U : Set L)
 let f : {x // x ∈ U} ↪ K := ⟨fun x => ⟨x.1, subset_adjoin k _ x.2⟩, fun _ _ h => Subtype.ext
  (Subtype.mk.inj h)⟩
 have j : adjoin K ({a} : Set L) = ⊤ := eq_top_iff.mpr fun _ _ => (@adjoin_le_iff k _ L _ _ _
  ((adjoin K _).restrictScalars k)).mpr (fun y h => (mem_insert.mp h).elim (· ▸ g9 K a) fun h =>
   (adjoin K _).algebraMap_mem ⟨y, subset_adjoin k _ h⟩) (t.symm ▸ trivial)
 refine ⟨K, U.attach.map f, by simp [u], eq_top_iff.mpr fun x _ => by
   rcases (adjoin_le_iff.mpr fun y h => ⟨f ⟨y, h⟩, subset_adjoin k _ (mem_map_of_mem f
    (mem_attach ..)), rfl⟩ : K ≤ (adjoin k _).map K.val) x.2 with ⟨_, z, e⟩
   rwa [Subtype.ext e.symm], if g : IsAlgebraic K a then .inl ⟨a, g, j⟩ else .inr ?_⟩
 let w : RatFunc K →ₐ[K] L := IsFractionRing.liftAlgHom fun P Q h => sub_eq_zero.mp (not_not.mp
  fun q => g ⟨P - Q, q, by rw [map_sub, h, sub_self]⟩)
 have s : Surjective w := fun _ => (g8.mpr ⟨RatFunc.X, (IsLocalization.lift_eq
  (M := nonZeroDivisors K[X]) _ X).trans (aeval_X a)⟩ : _ ≤ w.fieldRange) (j.symm ▸ trivial)
 let _ := w.toRingHom.toAlgebra; have : IsScalarTower k (RatFunc K) L := of_algebraMap_eq fun _ =>
  by change _ = w _; rw [algebraMap_apply k K (RatFunc K), w.commutes, ← algebraMap_apply k K L]
 exact ⟨‹_›, ‹_›, eq_top_iff.mpr fun x _ => by
  obtain ⟨r, e⟩ := s x; rw [← show algebraMap (RatFunc K) L r = x from e]
  exact (adjoin (RatFunc K) _).algebraMap_mem r⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {k L E : Type u} [Field k] [Field L] [Field E] [Algebra k L]
  [Algebra k E] [Algebra L E] [IsScalarTower k L E] [CharP k p] [CharP L p] [CharP E p]
  [Algebra (ZMod p) k] [Algebra (ZMod p) L] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) k L]
  [IsScalarTower (ZMod p) k E] [IsScalarTower (ZMod p) L E]
private abbrev fj (k E : Type u) [Field k] [Field E] [Algebra k E] [CharP k p] [CharP E p]
 [Algebra (ZMod p) k] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) k E] : Prop :=
 b1 E Ω[E⁄k] ∧ b1 E (dI k E p) ∧ ∀ (A : AdaptedPBasis k E p) n, Finite A.J ∧
  Finite A.I₁ ∧ b1 E (BarHH k E n) ∧ finrank E (BarHH k E n) = Nat.card (e5 A.J A.I₁ n)
private lemma eJ (h : fj k L) (n : ℕ) : b1 L (BarHH k L n) ∧
 finrank L (BarHH k L n) = bT (finrank L Ω[L⁄k]) (finrank L (dI k L p)) n :=
 let ⟨A⟩ := gN k L p; let ⟨_, _, f, r⟩ := h.2.2 A n
 ⟨f, by rw [r, go, fz (g5 A), fz (fR A)]⟩
omit [CharP k p] [CharP L p] in
private lemma jx : kaehlerJacobiMap k L p = mapBaseChange (ZMod p) k L :=
 restrictScalars_injective k (TensorProduct.ext' fun _ w => by
  obtain ⟨_, rfl⟩ := KaehlerDifferential.linearCombination_surjective _ _ w; simp [
   kaehlerJacobiMap, liftBaseChange_tmul, linearCombination_apply, Finsupp.sum, map_sum,
   ← IsScalarTower.algebraMap_smul L])
omit [CharP k p] [CharP L p] [CharP E p] in
private lemma jH {I : Type*} {u : I -> L ⊗[k] Ω[k⁄ZMod p]} (d : LinearIndependent L u)
 (m : ∀ i, KaehlerDifferential.map (ZMod p) (ZMod p) L E (kaehlerJacobiMap k L p (u i)) = 0) :
 ∃ w : I -> dI k E p, LinearIndependent E w := by
 classical
 let _ : Module.Free L (L ⊗[k] Ω[k⁄ZMod p]) := .of_divisionRing _ _
 let r := (Algebra.linearMap L E).restrictScalars k; let g := r.rTensor Ω[k⁄ZMod p]
 refine ⟨fun i => ⟨g (u i), (DFunLike.congr_fun (show ((kaehlerJacobiMap k E p).restrictScalars
  k).comp g = ((KaehlerDifferential.map _ _ L E).restrictScalars k).comp ((kaehlerJacobiMap k L
   p).restrictScalars k) from TensorProduct.ext' fun _ w => by
  obtain ⟨_, rfl⟩ := KaehlerDifferential.linearCombination_surjective _ _ w
  simp [g, r, jx, linearCombination_apply, Finsupp.sum, map_sum, algebraMap_smul,
   algebraMap_apply k L E]) _).trans (m i)⟩, linearIndependent_iff'.mpr fun s c o i l => ?_⟩
 obtain ⟨v, e⟩ := ((lapply i).comp d.repr).exists_extend
 let z := liftBaseChange E (r.comp ((v.restrictScalars k).comp (TensorProduct.mk k L _ 1)))
 have q t : z (g t) = algebraMap L E (v t) := TensorProduct.inductionOn t (fun x w => by
  rw [rTensor_tmul, show x ⊗ₜ[k] w = x • (1 : L) ⊗ₜ[k] w by simp [TensorProduct.smul_tmul']]
  simp [z, r, liftBaseChange_tmul]) fun _ _ a b => by simp [a, b]
 have f j : v (u j) = if j = i then 1 else 0 := by simpa [← Finsupp.single_apply] using
  (DFunLike.congr_fun e ⟨_, subset_span ⟨j, rfl⟩⟩).trans (congrArg (· i) (d.repr_eq_single j _ rfl))
 simpa [Submodule.coe_sum, map_sum, q, f, apply_ite (algebraMap L E), l] using
  congrArg (fun x : dI k E p => z x.1) o
omit [CharP k p] [CharP L p] [CharP E p] in
private lemma iw [b1 L (dI k L p)] :
 ∃ w : Fin (finrank L (dI k L p)) -> dI k E p, LinearIndependent E w :=
 let _ : Module.Free L (dI k L p) := .of_divisionRing _ _; let b := finBasis L (dI k L p)
 jH (b.linearIndependent.map' (Submodule.subtype _) (ker_subtype _)) fun i => by
  simp [show kaehlerJacobiMap k L p (b i) = 0 from (b i).2]
private lemma fY {j : ℕ} (o : ∀ [b1 E Ω[E⁄k]], j ≤ finrank E Ω[E⁄k]) {I : Type*} [Finite I]
 (y : ∃ u : I -> dI k E p, LinearIndependent E u)
 (H : ∀ n, b1 E (BarHH k E n) ∧ finrank E (BarHH k E n) ≤ bT j (Nat.card I) n) : fj k E := by
 have := gb (H 1).1; have w := o
 have M (A : AdaptedPBasis k E p) n : Finite A.J ∧ Finite A.I₁ ∧ b1 E (BarHH k E n) ∧
   finrank E (BarHH k E n) = Nat.card (e5 A.J A.I₁ n) := by
  obtain ⟨_, b, c⟩ := e3 k E; let _ := Classical.decRel (@WellOrderingRel A.J)
  let _ : LinearOrder A.J := linearOrderOfSTO WellOrderingRel
  have d m : Finite (e5 A.J A.I₁ m) ∧ Nat.card (e5 A.J A.I₁ m) ≤ finrank E (BarHH k E m) := by
   have f := (ct b c m).1.mp (H m).1; have l := thetaClass_linearIndependent A b c m
   have := l.finite; let _ := ofFinite (e5 A.J A.I₁ m)
   exact ⟨‹_›, (ct b c m).2 f ▸ card_eq_fintype_card.trans_le l.fintype_card_le_finrank⟩
  have := Module.Finite.finite_basis (g5 A); have := (d 2).1
  have : Finite A.I₁ := .of_injective (fun r => (⟨(∅, single r 1), by simp⟩ : e5 A.J A.I₁ 2))
   fun _ _ h => single_left_injective one_ne_zero (Prod.mk.inj (Subtype.mk.inj h)).2
  have := Module.Finite.of_basis (fR A); obtain ⟨_, u⟩ := y; let _ := ofFinite I
  have := card_eq_fintype_card.trans_le (u.fintype_card_le_finrank.trans_eq (fz (fR A)))
  have g := (d 1).2.trans (H 1).2; simp only [go, (ep ..).2.2.2.1] at g
  have e : Nat.card A.J = j := le_antisymm g (fz (g5 A) ▸ w)
  have q := (d 2).2.trans (H 2).2; simp only [go, e, (ep ..).2.2.2.2.1] at q
  exact ⟨‹_›, ‹_›, (H n).1, le_antisymm
   (by rw [go, e, show Nat.card A.I₁ = Nat.card I by omega]; exact (H n).2) (d n).2⟩
 obtain ⟨A⟩ := gN k E p; have := (M A 0).2.1; exact ⟨‹_›, .of_basis (fR A), M⟩
private lemma iS (h : fj k L) {x : E} (s : IsSeparable L x) (t : adjoin L ({x} : Set E) = ⊤) :
 fj k E :=
 have := iA s.isIntegral t; have : Algebra.IsSeparable L E :=
  ⟨fun _ => (g8 (K := separableClosure L E)).mpr s (t.symm ▸ trivial)⟩
 have := h.1; have := h.2.1; fY (fun [_] => (fV s.isIntegral t).1) (iw (L := L)) fun n =>
  let ⟨f, l⟩ := iu n (eJ h n).1; ⟨f, by simpa [(eJ h n).2] using l⟩
private lemma kK {b : L} (h : ∀ r : L, r ^ p ≠ b) (e : D (ZMod p) L b = 0) : False := by
 classical
 obtain ⟨A⟩ := gN L L p; have := cn p L L
 have o (c : {c : (∅ : Set L) →₀ ℕ // IsPExp p c}) : c.1 = 0 := Finsupp.ext (·.2.elim)
 let g (_ : {c : (∅ : Set L) →₀ ℕ // IsPExp p c}) : {c : A.I₀ ⊕ A.J →₀ ℕ // IsPExp p c} :=
  ⟨0, fun _ => hp.out.pos⟩
 have u : IsPIndep L p ∅ := by
  rw [IsPIndep, ← show A.fBasis.basis ∘ g = fun c => pMonom Subtype.val c.1 from _root_.funext
   fun c => by rw [comp_apply, A.fBasis.basis_apply, show (g c).1 = 0 from rfl, o c, a9,
    a9]]
  exact A.fBasis.basis.linearIndependent.comp g fun x y _ => Subtype.ext ((o x).trans (o y).symm)
 obtain ⟨t, s, i, f⟩ := aR (bP u fun y => by
  rcases mem_span_singleton.mp (span_mono (by
   rintro _ ⟨c, rfl⟩; change pMonom _ c.1 = (1 : L); rw [o c, a9]) y) with ⟨⟨_, r, d⟩, c⟩
  exact h r (d.trans (by rwa [Algebra.smul_def, mul_one] at c)))
 let q : t := ⟨b, s (.inl rfl)⟩; simpa [show (b9 i f).val q = b from rfl,
  ← Derivation.liftKaehlerDifferential_comp_D, e] using
  cb (b9 i f) (Pi.single q (1 : L)) q
private lemma kI (O : fj k L) (a : E) (U : IsAlgebraic L a) (J : adjoin L ({a} : Set E) = ⊤) :
 fj k E := by
 obtain ⟨e, g, r, c⟩ := exists_separable_of_irreducible p (minpoly.irreducible U.isIntegral)
  hp.out.ne_zero
 have s : IsSeparable L (a ^ p ^ e) := r.of_dvd (minpoly.dvd L _
  (by simpa [← c, expand_aeval] using minpoly.aeval L a))
 clear g r c; induction e generalizing L E a with
 | zero => exact iS O (by simpa using s) J
 | succ e i =>
  let K := adjoin L ({a ^ p} : Set E); let b : K := ⟨a ^ p, g9 L _⟩
  have := il (algebraMap L K).injective p; have : IsScalarTower k K E := of_algebraMap_eq fun _ =>
   rfl
  have := cn p k K; have := cn p L K; have := cn p K E
  have Q := i O b ((isAlgebraic_algebraMap_iff K.val.injective).mp (U.pow p))
   (eq_top_iff.mpr fun x _ => by
    rcases (g8.mpr ⟨b, g9 L b, rfl⟩ : K ≤ (adjoin L _).map K.val) x.2 with ⟨_, _, e⟩
    rwa [Subtype.ext e.symm]) (by
   rw [IsSeparable, ← minpoly.algebraMap_eq K.val.injective]
   change (minpoly L ((a ^ p) ^ p ^ e)).Separable; rwa [← pow_mul, ← pow_succ'])
  have t : adjoin K ({a} : Set E) = ⊤ := eq_top_iff.mpr fun _ _ => (@g8 L _ E _ _ a
   ((adjoin K _).restrictScalars L)).mpr (g9 K a) (J.symm ▸ trivial)
  by_cases m : a ∈ Set.range (algebraMap K E)
  · rcases m with ⟨c, e⟩; exact iS Q (e ▸ isSeparable_algebraMap c) t
  have := Q.1; have := Q.2.1; have M := monic_X_pow_sub_C b hp.out.ne_zero
  have P (r : K) : r ^ p ≠ b := fun h => m ⟨r, frobenius_inj E p (show _ ^ p = a ^ p by
   rw [← map_pow, h]; rfl)⟩
  have v : aeval a (X ^ p - C b) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl
  have g := (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp.out P)
   v M).symm; have I : IsIntegral K a := ⟨_, M, v⟩
  let o : Basis (Fin p) K E := ((adjoin.powerBasis I).basis.reindex (finCongr (by
   rw [adjoin.powerBasis_dim, g, natDegree_X_pow_sub_C]))).map
   ((equivOfEq t).trans topEquiv).toLinearEquiv
  obtain ⟨_, w, x⟩ := e3 k K; obtain ⟨_, z, y⟩ := e3 k E
  have S := cT a o (fun _ => by simp [o]) b rfl w x z y; by_cases d : D k K b = 0
  · obtain ⟨u, l⟩ := (exact_mapBaseChange_map (ZMod p) k K (D (ZMod p) K b)).mp
     ((map_D (ZMod p) k K K b).trans d); rw [← jx] at l
    let _ : Module.Free K (dI k K p) := .of_divisionRing _ _; let B := finBasis K (dI k K p)
    refine fY (fun [_] => (fV I t).2 fun q => by
     rw [g, map_sub, (iL a q).1, ← q.1.liftKaehlerDifferential_comp_D, d]
     simp [cQ, ← monomial_one_right_eq_X_pow, derivative_monomial, CharP.cast_eq_zero])
     (I := Option (Fin (finrank K (dI k K p)))) (jH (u := Option.elim' u (Subtype.val ∘ B))
      (linearIndependent_option.mpr ⟨B.linearIndependent.map' (Submodule.subtype _) (ker_subtype _),
       fun c => kK (p := p) P (l.symm.trans ((span_le (p := ker (kaehlerJacobiMap k K p))).mpr
        (by rintro _ ⟨i, rfl⟩; exact (B i).2) c))⟩) fun
      | none => by simp [l, show algebraMap K E b = a ^ p from rfl, Derivation.leibniz_pow,
        ← Nat.cast_smul_eq_nsmul E, CharP.cast_eq_zero]
      | Option.some q => by simp [show kaehlerJacobiMap k K p (B q) = 0 from (B q).2]) fun n => ?_
    have N r (_ : r ≤ n) := (ct w x r).1.mp (eJ Q r).1; obtain ⟨f, r⟩ := S.1 n N
    exact ⟨(ct z y n).1.mpr f, by
     rw [(ct z y n).2 f, card_eq_fintype_card, Fintype.card_option, Fintype.card_fin,
      (ep ..).2.2.2.2.2]; exact r.trans_eq (sum_congr rfl fun _ _ =>
      ((ct w x _).2 (N _ (Nat.sub_le ..))).symm.trans (eJ Q _).2)⟩
  obtain ⟨A, j, c⟩ := kr b d; have H := Q.2.2 A; have := (H 0).1; have := (H 0).2.1
  refine fY (fun [_] => (fV I t).1) (iw (L := K)) fun n => ?_
  obtain ⟨f, r⟩ := S.2 A j c (fun {_} m => by
   have c := (ct w x m).1.mp (H m).2.2.1; have l := thetaClass_linearIndependent A w x m
   let _ := @ofFinite _ (bU A.J A.I₁ m)
   exact ⟨.mk l (eq_top_of_finrank_eq ((finrank_span_eq_card l).trans (by
    rw [← card_eq_fintype_card, ← (H m).2.2.2, (ct w x m).2 c]))).ge, fun _ => by simp⟩) n
  exact ⟨(ct z y n).1.mpr f, ((ct z y n).2 f).trans_le (r.trans_eq (by
   simp [go, fz (g5 A), fz (fR A)]))⟩
end
private lemma cJ {p : ℕ} [hp : Fact p.Prime] :
    ∀ (c : ℕ) (k E : Type u) [Field k] [Field E] [Algebra k E] [CharP k p] [CharP E p]
      [Algebra (ZMod p) k] [Algebra (ZMod p) E] [IsScalarTower (ZMod p) k E]
      (S : Finset E), S.card = c -> IntermediateField.adjoin k (S : Set E) = ⊤ →
      FiniteDimensional E (Ω[E ⁄ k]) ∧
      FiniteDimensional E (ImperfectionModule k E p) ∧
      ∀ (A : AdaptedPBasis k E p) (n : ℕ),
        Finite A.J ∧ Finite A.I₁ ∧ FiniteDimensional E (BarHH k E n) ∧
        Module.finrank E (BarHH k E n) = Nat.card (ExtPolyIdx A.J A.I₁ n) := by
 intro c; induction c with
 | zero =>
  intro k E _ _ _ _ _ _ _ _ _ d a; exact fY (I := Fin 0) (fun [_] => Nat.zero_le _)
   ⟨isEmptyElim, linearIndependent_empty_type⟩ (by simpa using jM d a)
 | succ c i =>
  intro k E _ _ _ _ _ _ _ _ _ d a; obtain ⟨L, T, t, b, s⟩ := jL d a
  have := il (algebraMap k L).injective p; have := cn p k L; have := cn p L E
  have h := i k L T t b; rcases s with ⟨x, g, j⟩ | ⟨_, _, j⟩
  · exact kI h x g j
  · let R := RatFunc L; have := il (algebraMap L R).injective p; have := cn p k R
    have := cn p L R; have := cn p R E; have := h.1; have := h.2.1
    exact iS (L := R) (fY (fun [_] => je) (iw (L := L)) fun n =>
     let ⟨f, l⟩ := jj (k := k) (L := L) n fun r _ => (eJ h r).1; ⟨f, l.trans_eq (by
      cases n <;> [simp [(ep ..).1, (eJ h 0).2]; simp [(ep ..).2.2.1, (eJ h _).2]])⟩)
     (map_zero (algebraMap R E) ▸ isSeparable_algebraMap 0) j
private lemma cv :
    ∀ (c : ℕ) (k E : Type u) [Field k] [Field E] [Algebra k E] [CharZero k]
      (S : Finset E), S.card = c -> IntermediateField.adjoin k (S : Set E) = ⊤ →
      FiniteDimensional E (Ω[E ⁄ k]) ∧
      ∀ n : ℕ, FiniteDimensional E (BarHH k E n) ∧
        Module.finrank E (BarHH k E n) ≤ (Module.finrank E (Ω[E ⁄ k])).choose n := by
 intro c; induction c with
 | zero => intro k E _ _ _ _ _ d a; have h := jM d a; exact ⟨gb (h 1).1, fun n => ⟨(h n).1,
   (h n).2.trans (by cases n <;> [simp [(ep 0 0).1]; simp [(ep 0 0).2.1]])⟩⟩
 | succ c i =>
  intro k E _ _ _ _ _ d a; obtain ⟨L, T, t, b, s⟩ := jL d a; obtain ⟨_, h⟩ := i k L T t b
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  rcases s with ⟨x, g, j⟩ | ⟨_, _, j⟩
  · have := iA g.isIntegral j; have d n := iu (M := E) n (h n).1; have := gb (d 1).1
    exact ⟨‹_›, fun n => ⟨(d n).1, (d n).2.trans ((h n).2.trans
     (Nat.choose_le_choose n (fV g.isIntegral j).1))⟩⟩
  · let R := RatFunc L; have := charZero_of_injective_algebraMap (algebraMap L R).injective
    have := iA isIntegral_zero j; have u n := jj (k := k) (L := L) n fun r _ => (h r).1
    have d n := iu (L := R) (M := E) n (u n).1; have := gb (u 1).1; have := gb (d 1).1
    exact ⟨‹_›, fun n => ⟨(d n).1, ((d n).2.trans (u n).2).trans ((show _ ≤ (_ + 1).choose n by
     cases n <;> [simpa using (h 0).2; simpa [Nat.choose_succ_succ, add_comm] using
      add_le_add (h _).2 (h _).2]).trans (Nat.choose_le_choose n
       ((je (k := k) (L := L)).trans (fV isIntegral_zero j).1)))⟩⟩
end
section
open Finset Submodule MvPolynomial LinearMap Finsupp IntermediateField Module
open Nat (sub_add_cancel)
open Function (update ne_iff)
open Equiv (Perm swap)
open Fin (last elim0 cases)
open Subsingleton (elim)
private lemma iO {a m} (h : a < m + 1) : 2 * a + 2 * (m - a) = 2 * m := by omega
private lemma fy {T} (f g : Fin 2 -> T) (p : f 0 = g 0) (q : f 1 = g 1) : f = g :=
 funext fun | 0 => p | 1 => q
private lemma fA {M : Type u} [AddCommGroup M] (g : Perm (Fin 2) -> M) :
 (∑ s, Perm.sign s • g s) = g 1 - g (swap 0 1) := by
 have n : 1 ≠ swap (0 : Fin 2) 1 := (by cases congrArg (· 0) ·)
 rw [<- eq_univ_of_card _ (by rw [card_pair n]; rfl), sum_pair n]
 simp [Perm.sign_swap Fin.zero_ne_one, sub_eq_add_neg]
section
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F] {b : Basis (Option ι) k F}
private noncomputable def aY {r s m} (e : r + s = m) (x : NormChain b r) (y) :=
 normChainCast b e (normShuf b r s x y)
private lemma eF {m} (e : 0 + m = m) (x) : aY (b := b) e (single elim0 1) x = x :=
 by simp [aY, am, ax, aa]
private lemma gF {m} (e : m + 0 = m) (x) : aY (b := b) e x (single elim0 1) = x :=
 by simp [aY, ay, aa]
private lemma gP {r s m} (e : r + s = m) (x : NormChain b r) (y) : aY e x y = (-1 : ℤ) ^ (r * s)
 • aY ((add_comm s r).trans e) y x := by
 subst e; rw [aY, aY, aa, normShuf_comm, smul_smul, <- pow_add, <- two_mul,
  pow_mul]; simp
private lemma dM {r s t a c m} (p : r + s = a) (q : s + t = c) (e : a + t = m) (f : r + c = m)
 (x : NormChain b r) (y z) : aY e (aY p x y) z = aY f x (aY q y z) := by
 subst p q e; simp [aY, <- normShuf_assoc, ax, aa]
private lemma f5 {n} (x : F) : ah b n x = linearCombination k (normCons b n)
 (normProj b x) := by simp [ah, linearCombination_apply, algebraMap_smul]
private lemma gI {n} (w : Fin n -> ι) : normChainGen b n 1 (b ∘ some ∘ w) = single w 1 := by
 classical
 ext u; by_cases h : w = u; · simp [normChainGen, aj, a3, h]
 obtain ⟨t, e⟩ := ne_iff.1 h; simp only [normChainGen, one_smul, mapRange_apply, aj,
  Function.comp_apply, a3, single_eq_of_ne' h]
 rw [prod_eq_zero (mem_univ t), map_zero]; exact single_eq_of_ne' e
private noncomputable def c6 (A B : ∀ m, NormChain b (2 * m)) (m) :=
 ∑ a : Fin (m + 1), aY (iO a.2) (A a.1) (B (m - a.1))
private lemma dv : (∀ z, normDivPow b z 0 = single elim0 1) ∧
 (∀ w c m, normDivPow b (single w c) m = c ^ m • singleDivPow b (w 0) (w 1) m) ∧ ∀ x y, normDivPow b
 (x + y) = c6 (normDivPow b x) (normDivPow b y) := by
 classical
 have g A B : c6 (b := b) A B = c6 B A := funext fun m => (Equiv.sum_comp Fin.revPerm
  _).symm.trans (sum_congr rfl fun a _ => (gP ..).trans (by
   have r : (Fin.revPerm a).1 = m - a.1 := (Fin.val_rev a).trans (by omega)
   rw [((even_two_mul _).mul_right _).neg_one_pow, one_zsmul]; exact (fun c d (p : c = a.1)
    (q : d = m - a.1) e => (by subst p q; rfl : aY e (B c) (A d) = _)) _ _ (by omega) r _))
 let j := normDivPowList b 0 []; let T := ∀ m, NormChain b (2 * m)
 have i A : c6 j A = A := funext fun _ => (Finset.sum_eq_single 0 (fun a _ h => by
  rcases a with ⟨_ | a, _⟩; · exact (h rfl).elim
  change aY _ 0 _ = 0; simp [aY]) (by simp)).trans (eF _ _)
 let _ : CommMonoid T := {
  one := j, mul := c6, mul_comm := g, one_mul := i, mul_one A := (g A _).trans (i A)
  mul_assoc A B D := funext fun m => by
   change c6 (c6 A B) D m = c6 A (c6 B D) m
   simp only [c6, aY, map_sum, LinearMap.sum_apply, sum_sigma']
   exact sum_bij (fun p _ => ⟨⟨p.2.1, by omega⟩, ⟨p.1.1 - p.2.1, by dsimp; omega⟩⟩)
    (fun _ _ => mem_univ _) (fun ⟨u, _⟩ _ ⟨v, _⟩ _ h => by
     have := congrArg (·.1.1) h; have := congrArg (·.2.1) h; dsimp at *
     cases (Fin.ext (by omega) : u = v); exact congrArg _ (Fin.ext (by omega)))
    (fun p _ => ⟨⟨⟨p.1.1 + p.2.1, by omega⟩, ⟨p.1.1, by dsimp; omega⟩⟩, mem_univ _, Sigma.ext rfl
     (heq_of_eq (Fin.ext (by dsimp; omega)))⟩) fun p _ => (fun d (h : d = m - p.1.1) e f =>
     (by subst h; exact dM .. : aY _ (aY ..) _ = aY e _ (aY f _ (D d)))) _
     (by dsimp; omega) _ _ }
 let S (w : Fin 2 -> ι) (c : F) m := c ^ m • singleDivPow b (w 0) (w 1) m
 let _ := linearOrderOfSTO (@WellOrderingRel (Fin 2 -> ι))
 have l z {s} (n : z.support ⊆ s) : normDivPow b z = ∏ w ∈ s, S w (z w) :=
  let v := z.support; (show normDivPowList b z (v.sort _) = (List.map _ (v.sort _)).prod by
   induction v.sort (· <= ·) with
   | nil => exact funext fun | 0 | _ + 1 => rfl
   | cons _ _ o =>
    rw [List.map_cons, List.prod_cons, <- o]; exact funext fun _ => by
     change _ = c6 ..; simp [normDivPowList, c6, aY, S]).trans
  ((((v.sort_perm_toList _).map _).prod_eq.trans (v.prod_map_toList _)).trans
   (prod_subset n fun _ _ h => funext fun
    | 0 => by simp [S, singleDivPow]; rfl | _ + 1 => by simp [S, notMem_support_iff.1 h]; rfl))
 refine ⟨fun z => by change normDivPowList b z _ 0 = _; induction z.support.sort (· <= ·) with
   | nil => rfl | cons _ _ o => simpa [normDivPowList, singleDivPow, o, aY] using eF rfl _,
  fun _ _ _ => by simpa [S] using congrFun (l (single ..) support_single_subset) _, fun x y => ?_⟩
 rw [l (x + y) support_add, l x subset_union_left, l y subset_union_right]
 refine (prod_congr rfl fun w _ => funext fun m => ?_).trans (prod_mul_distrib (M := T))
 let d := singleDivPow b (w 0) (w 1)
 simp only [S, Finsupp.add_apply, add_pow, sum_smul]; symm
 refine (sum_fin_eq_sum_range _).trans (sum_congr rfl fun a h => ?_); have o := mem_range.1 h
 simp only [dif_pos o, aY, LinearMap.smul_apply, map_smul, smul_smul]
 rw [(fun r (p : a + r = m) e => (by subst p; exact bJ b .. :
  normChainCast b e (normShuf b _ _ (d a) (d r)) = m.choose a • d m)) (m - a) (by omega),
  <- Nat.cast_smul_eq_nsmul F, smul_smul]; congr 1; ring
private lemma ir {n z} (h : z ∈ normCycles b n) : normDiffExt b n z = 0 :=
 by rcases n with _ | _ | _ <;> [rfl; rfl; exact h]
private lemma js {a c} (e : a = c) {z} (h : z ∈ range (normDiff b a)) : normChainCast b e z ∈
 range (normDiff b c) := by subst e; rwa [aa]
variable (b)
private lemma dO {r₁ s₁ r₂ s₂ m} (hs : Even (s₁ * r₂)) (e₁ : r₁ + s₁ + (r₂ + s₂) = m)
 (e₂ : r₁ + r₂ + (s₁ + s₂) = m) (x₁ y₁ x₂ y₂) : normChainCast b e₁ (normShuf b _ _
 (normShuf b r₁ s₁ x₁ y₁) (normShuf b r₂ s₂ x₂ y₂)) = normChainCast b e₂ (normShuf b _ _
 (normShuf b r₁ r₂ x₁ x₂) (normShuf b s₁ s₂ y₁ y₂)) := by
 have u {r s} x y : normShuf b r s x y = aY rfl x y := (aa ..).symm
 change aY e₁ _ _ = aY e₂ _ _
 rw [u x₁, u x₁, dM rfl (by omega : _ = r₂ + (s₁ + s₂)) e₁ (by omega), dM rfl rfl e₂
  (by omega)]; congr 1; rw [u x₂, u y₁, <- dM rfl rfl (by omega) (by omega), gP rfl y₁,
  hs.neg_one_pow, one_zsmul, dM (add_comm ..) rfl _ rfl]
private lemma bt (c v) : normChainGen b 0 c v = single elim0 c :=
 Finsupp.ext fun u => by simp [elim u elim0, normChainGen, aj]
private lemma aF (x) {n} (v) :
 ((normProj b x).sum fun i c => algebraMap k F c • normCons b n i) (normChainGen b n 1 v) =
 normChainGen b (n + 1) 1 (Fin.cons x v) := by
 classical
 ext u
 have c i z : normCons b n i z u = ite (u 0 = i) (z (tailTuple u)) 0 := induction_linear z
  (by simp) (fun _ _ p q => by simp [p, q]; split_ifs <;> simp) fun w _ => by
   by_cases g : u 0 = i <;> simp [normCons, Finsupp.single_apply, g, show Fin.cons i w = u ↔
    u 0 = i ∧ w = tailTuple u from ⟨(· ▸ ⟨rfl, rfl⟩), fun h =>
     funext (cases h.1.symm (congrFun h.2))⟩]
 simp only [normChainGen, one_smul, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
  finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, c, mul_ite, mul_zero, mapRange_apply,
  aj, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, map_mul, Finset.sum_ite_eq,
  Finsupp.mem_support_iff]; split_ifs with h <;> [rfl; simp [not_not.1 h]]
private noncomputable def ae {n} (z) (hz : z ∈ normCycles b n) : NormHH b n :=
 Submodule.Quotient.mk ⟨z, hz⟩
section
variable (hb : b none = 1)
include hb
private lemma iM {r s x y} (u : x ∈ normCycles b r) (w : y ∈ range (normDiff b s)) :
 normShuf b r s x y ∈ range (normDiff b _) := let ⟨v, t⟩ := w
 ⟨(-1 : ℤ) ^ r • normShuf b r (s + 1) x v, by
  have d : normDiffExt b (s + 1) v = normDiff b s v := by
   cases s <;> [exact (LinearMap.congr_fun (be _ hb) _).symm; rfl]
  simpa [ir u, aa, smul_smul, <- pow_add, <- two_mul, pow_mul, <- t, d] using
   congrArg ((-1 : ℤ) ^ r • ·) (normDiff_normShuf _ hb r _ x v (by omega))⟩
private lemma jv {r s x} (u : x ∈ range (normDiff b r)) {y} (w : y ∈ normCycles b s) :
 normShuf b r s x y ∈ range (normDiff b _) := by
 have c := gP rfl x y; rw [aY, aa, <- Int.cast_smul_eq_zsmul F] at c
 exact c ▸ smul_mem _ _ (js (add_comm ..) (iM b hb w u))
private noncomputable def bo (x : F) : NormHH b 1 :=
 ae b (normChainGen b 1 1 ![x]) (LinearMap.congr_fun (be b hb) _)
private lemma ai {r s x} (hx : x ∈ normCycles b r) {y}
 (hy : y ∈ normCycles b s) : normShuf b r s x y ∈ normCycles b (r + s) := by
 rcases (r + s).eq_zero_or_pos with e | h
 · simpa [ax, aa] using
   an _ hb e.symm (mem_top : normChainCast b e _ ∈ _)
 have c := an _ hb (sub_add_cancel h) (show normDiff b _ _ = 0 by
  simpa [ir hx, ir hy] using normDiff_normShuf _ hb r s x y h)
 rwa [ax, aa] at c
private lemma av {n} (v) : normExtChain b n
 v ∈ normCycles b n := by induction n with | zero => exact mem_top | succ _ ih =>
  exact an _ hb (add_comm 1 _)
   (ai _ hb (LinearMap.congr_fun (be _ hb) _) (ih _))
private noncomputable def bQ (r s) : NormHH b r →ₗ[F] NormHH b s →ₗ[F] NormHH b (r + s) :=
 have m {u v p q} (e : u = v) : ae b (n := r + s) u p = ae b v q := by subst e; rfl
 liftQ (normBoundaries b r) ⟨⟨fun x => liftQ (normBoundaries b s)
  ⟨⟨fun y => ae b _ (ai b hb x.2 y.2), fun _ _ => m (map_add ..)⟩,
   fun _ _ => m (map_smul ..)⟩ fun _ h => (Quotient.mk_eq_zero _).2 (iM b hb x.2 h),
  fun _ _ => ext (Quotient.ind' fun _ => m (by simp))⟩,
  fun _ _ => ext (Quotient.ind' fun _ => m (by simp))⟩
  fun _ h => ext (Quotient.ind' fun y => (Quotient.mk_eq_zero _).2 (jv b hb h y.2))
private lemma bq {n} (v) : normDiff b n
 (normChainGen b (n + 1) 1 v) = normChainGen b n (v 0) (tailTuple v) +
 (∑ j, (-1 : ℤ) ^ (j.1 + 1) • normChainGen b n 1 (contractTuple j v)) + (-1 : ℤ) ^ (n + 1) •
 normChainGen b n (v (last n)) (initTuple v) := by
 classical ext w; let g u : F := ite (u = w) 1 0
 have c := aT _ hb n g
 have p z : z w = normPair b n (a4 b n g) z := induction_linear z (by simp)
  (fun _ _ => by simp_all) fun u _ => by
   by_cases h : u = w <;> simp [g, ak, a5, h]
 rw [p, p, <- af _ hb c, aH _ hb
  (ao c)]
 simp only [map_add, map_sum, map_zsmul, aH _ hb c, one_mul,
  mul_comm (v (last n))]; rfl
end
private lemma bw (x y) : ∀ m, normDivPow b (x + y) m =
 ∑ a : Fin (m + 1), normChainCast b (iO a.2) (normShuf b _ _ (normDivPow b x a.1)
 (normDivPow b y (m - a.1))) := congrFun (dv.2.2 x y)
private lemma dt (z) : normDivPow b z 0 = single elim0 1 := dv.1 z
private lemma bO (c : F) (z m) : normDivPow b (c • z) m = c ^ m •
 normDivPow b z m := by
 classical
 induction z using induction_linear generalizing m with
 | zero => cases m <;> simp [dv.1, aJ]
 | single => simp [dv.2.1, mul_pow, mul_smul] | add _ _ p q =>
  simp only [smul_add, bw, Finset.smul_sum]; exact sum_congr rfl fun a _ => by
   simp [p, q, smul_smul, <- pow_add, sub_add_cancel (Nat.le_of_lt_succ a.2)]
private lemma jF (D : ∀ _, (ι →₀ k) →ₗ[k] _ →ₗ[F] _) :
 let B v := Nat.rec (single elim0 1) (D · v) (motive := fun q => NormChain b (2 * q))
 (∀ c d q r s (e : _ = 2 * (q + 1)) f g, aY e (B c (r + 1)) (B d (s + 1)) =
  D q c (aY f (B c r) (B d (s + 1))) + D q d (aY g (B c (r + 1)) (B d s))) ->
 (∀ i, normDivPow b (B (single i 1) 1) = B (single i 1)) -> ∀ u, normDivPow b (B u 1) = B u := by
 classical
 intro B J P u
 have Q c d : B (c + d) = c6 (B c) (B d) := funext fun q => by induction q with
  | zero => simp [B, c6, eF] | succ q T =>
   have h r s (e : _ = 2 * (q + 1)) : aY e (B c r) (B d s) =
    (if _ : 0 < r then D q c (aY (by omega) (B c (r - 1)) (B d s)) else 0) +
    (if _ : 0 < s then D q d (aY (by omega) (B c r) (B d (s - 1))) else 0) := by
    rcases r with _ | r <;> rcases s with _ | s <;> [omega;
     (cases (by omega : s = q); simp [B, eF]);
     (cases (by omega : r = q); simp [B, gF]); exact J c d q r s e _ _]
   have u f {r s t e g} (p : s = t) : D q f (aY e (B c r) (B d s)) =
    D q f (aY g (B c r) (B d t)) := by subst p; rfl
   change D q _ (B _ q) = _; simp only [T, map_add, c6, h, sum_add_distrib, map_sum,
    LinearMap.add_apply]; symm; exact congrArg₂ _
    (by rw [Fin.sum_univ_succ, dif_neg (by simp), zero_add]; exact sum_congr rfl fun i _ =>
     (dif_pos i.1.succ_pos).trans (u c (Nat.succ_sub_succ ..)))
    (by rw [Fin.sum_univ_castSucc, dif_neg (by simp), add_zero]; exact sum_congr rfl fun i _ =>
     (dif_pos (Nat.sub_pos_of_lt i.2)).trans (u d (Nat.sub_right_comm ..)))
 have R (r : k) c q : B (r • c) q = algebraMap k F r ^ q • B c q := by induction q with
  | zero => simp [B] | succ q T => change D q _ (B _ q) = _; rw [T, map_smul, map_smul,
   LinearMap.smul_apply, <- algebraMap_smul F r, smul_smul, <- pow_succ]
 refine induction_linear u (funext fun q => by cases q <;> simp [B, dv.1, aJ])
  (fun c d p q => by rw [(by simp [B] : B _ 1 = B c 1 + B d 1), dv.2.2, p, q, Q]) fun i r =>
  funext fun q => by rw [<- smul_single_one i r, R, R, pow_one, bO, congrFun (P i) q]
private lemma ck (z) : normDivPow b z 1 = z := by
 classical
 exact induction_linear z (aJ b 0) (fun _ _ p q => by
  rw [bw, Fin.sum_univ_two]; dsimp
  change aY .. + aY .. = _; rw [p, q, dv.1, dv.1, eF, gF, add_comm])
  fun w _ => by simp [dv.2.1, singleDivPow, normCons, fy (Fin.cons _ (Fin.cons _ _)) w rfl rfl]
end
section
variable {k E F ιE ιF : Type u} [Field k] [CommRing E] [CommRing F] [Algebra k E] [Algebra k F]
 (φ : E →ₐ[k] F) (bE : Basis (Option ιE) k E)
section
variable (bF : Basis (Option ιF) k F)
private noncomputable def ab (n) : NormChain bE n →ₗ[k] NormChain bF n := lsum k
 fun u => ⟨⟨fun c => φ c • normChainGen bF n 1 fun t => φ (bE (some (u t))),
  fun _ _ => by rw [map_add, add_smul]⟩,
  fun _ _ => by simp [Algebra.smul_def, map_mul, mul_smul, φ.commutes]⟩
private lemma bc (m a x) :
 ab φ bE bF m (a • x) = φ a • ab φ bE bF m x :=
 induction_linear x (by simp) (fun _ _ => by simp_all [smul_add]) fun _ _ => by
  simp [ab, mul_smul]
private lemma aG {m₁ m₂} (hm : m₁ = m₂) (x) :
 ab φ bE bF m₂ (normChainCast bE hm x) = normChainCast bF hm (ab φ bE bF m₁ x)
 := by subst hm; simp [aa]
private lemma ar : ab φ bE bF 0 (single elim0 1) = single elim0 1 :=
 by simp [ab, bt]
variable {bF}
private lemma eT {m i z} : ab φ bE bF (m + 1) (normCons bE m i z) =
 ah bF m (φ (bE (some i))) (ab φ bE bF m z) :=
 induction_linear z (by simp) (fun _ _ => by simp_all) fun u r => by
  rw [(by simp [normCons] : normCons bE m i _ = single (Fin.cons i u) r)]
  simp only [ab, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
   ah, aF]; congr 2; exact funext (cases rfl fun _ => rfl)
variable (bF)
private lemma a8 : ∀ r s (x : NormChain bE r) (y : NormChain bE s),
 ab φ bE bF (r + s) (normShuf bE r s x y) = normShuf bF r s
 (ab φ bE bF r x) (ab φ bE bF s y) := by
 let M := ab φ bE bF
 have b {n} (w : Fin (n + 1) -> ιE) : single w (1 : E) = normCons bE n (w 0) (single (Fin.tail w) 1)
  := by simp [normCons, Fin.cons_self_tail]
 have h r s (u : Fin r -> ιE) (v : Fin s -> ιE) : M _ (normShuf bE r s (single u 1) (single v 1)) =
  normShuf bF r s (M r (single u 1)) (M s (single v 1)) := by induction r generalizing s with
  | zero => simp [M, elim u elim0, ar, am,
   aG] | succ r c => induction s with
   | zero => simp [M, elim v elim0, ar, ay]
   | succ s e => exact (normChainCast bF (by omega : _ = r + s + 2)).injective (by
    dsimp only [M] at c e ⊢; rw [<- aG, b u, b v, cB, map_add, map_zsmul,
     eT, eT, aG, <- b, <- b, e]; erw [c (s + 1)]; rw [b u, b v,
     eT, eT, <- bs])
 exact fun _ _ x y => induction_linear x (by simp) (fun _ _ => by simp_all) fun u a =>
  induction_linear y (by simp) (fun _ _ => by simp_all) fun v d => by
   rw [<- smul_single_one u a, <- smul_single_one v d]
   simp only [map_smul, LinearMap.smul_apply, bc]; rw [h]
end
variable (hbE : bE none = 1) (bF : Basis (Option ιF) k F) (hbF : bF none = 1)
include hbE hbF
private lemma bj {n} (v) :
 ab φ bE bF n (normChainGen bE n 1 v) = normChainGen bF n 1 (φ ∘ v) := by
 induction n with
 | zero => simp [bt, ar] | succ n c =>
  rw [<- Fin.cons_self_tail v, <- aF, (funext (cases rfl fun _ => rfl) :
   φ ∘ Fin.cons _ _ = Fin.cons (φ (v 0)) (φ ∘ Fin.tail v)), <- aF, <- c,
   <- ah, <- ah]; simp only [f5, show normProj bF (φ (v 0)) =
   linearCombination k (normProj bF ∘ φ ∘ bE ∘ some) (normProj bE (v 0)) by
    rw [<- bE.linearCombination_repr (v 0)]; exact induction_linear (bE.repr _) (by simp)
     (fun _ _ => by simp_all) fun o _ => by cases o <;>
      simp [hbE, bW _ hbF, bW _ hbE, a3]]
  simp [linearCombination_apply, Finsupp.sum, map_sum, eT, f5]
private lemma jq {n} (a) (v : Fin n -> E) : ab φ bE bF n (normChainGen bE n a v) =
 normChainGen bF n (φ a) (φ ∘ v) := by
 rw [(by simp [normChainGen] : normChainGen bE n a v = a • normChainGen bE n 1 v),
  bc, bj _ _ hbE _ hbF]; simp [normChainGen]
private lemma aQ (n z) :
 ab φ bE bF n (normDiff bE n z) = normDiff bF n (ab φ bE bF (n + 1) z) :=
 induction_linear z (by simp) (fun _ _ => by simp_all) fun u c => by
  rw [<- smul_single_one u c]; simp only [map_smul, bc]; rw [<- gI,
   bq _ hbE, bj _ _ hbE _ hbF, bq _ hbF]
  have hct (j : Fin n) : φ ∘ contractTuple j (bE ∘ some ∘ u) =
    contractTuple j (φ ∘ bE ∘ some ∘ u) := funext fun _ => by
   simp only [Function.comp_apply, contractTuple]; split_ifs <;> simp
  simp only [map_add, map_sum, map_zsmul, jq _ _ hbE _ hbF, map_one, hct]; rfl
private lemma cd (z m) :
 ab φ bE bF (2 * m) (normDivPow bE z m) = normDivPow bF (ab φ bE bF 2 z) m :=
 by
 classical
 let _ := hbE; let _ := hbF; let b : NormChain bF 0 := single elim0 1; let V := normDivPow bF
 generalize eC : (fun n => linearCombination k (normCons bF n)) = C
 let G q f g := (C (2 * q + 1) f).comp (C _ g)
 have l {r s t} f g u v (e : _ = t + 1) : aY e (C r f u) (C s g v) = C t f (aY (by omega)
  u (C s g v)) + (-1 : ℤ) ^ (r + 1) • C t g (aY (by omega) (C r f u) v) := by
  let K := linearCombination k (bF ∘ some)
  have p q : normProj bF (K q) = q := by induction q using induction_linear <;>
   simp_all [K, a3]
  cases (by omega : t = r + s + 1); simpa only [aY, f5, <- eC, p, aa] using
   bs bF r s (K f) (K g) u v
 have A q : (-1 : ℤ) ^ (2 * q + 1 + 1) = 1 := (even_two_mul (q + 1)).neg_one_pow
 let a f g q : NormChain bF (2 * q) := Nat.rec b (G · f g) q
 have H f g : V (a f g 1) = a f g := jF bF
  (fun q => ⟨⟨(G q f ·), fun _ _ => by simp [G, comp_add]⟩, fun _ _ => by simp [G, comp_smul]⟩)
  (fun c d q r s e _ _ => by
   dsimp [G]; rw [l f f (C (2 * r) c _) (C (2 * s) d _) (e : _ = 2 * q + 1 + 1), l c f, l f d]
   simp [A, ((even_two_mul r).add_one).neg_one_pow, add_assoc]) (fun j => by
   let y := single j (1 : k); let w := C 0 y b; let P := add_comm 1
   have L : aY rfl w w = 0 := by simpa [w, b, eF, gF] using l y y b b rfl
   have N x q : C _ y (a x y q) = aY (P _) w (a x y q) := by induction q with
    | zero => exact (gF _ _).symm | succ q T =>
     have Z : aY (P _) w (C _ y (a x y q)) = 0 := by
      rw [T, <- dM rfl (P _) (by omega) (P _), L]; simp [aY]
     have h := (l y x b (C (2 * q) y (a x y q)) (by omega : _ = 2 * q + 2 + 1)).symm
     rwa [eF, Z, map_zero, smul_zero, add_zero] at h
   have O {r s t} u v (e : _ = t) : aY e (C _ y (a u y r)) (C _ y (a v y s)) = 0 := by
    subst e; rw [N, N, dM (P _) rfl rfl (by omega), <- dM rfl (P _) (by omega) rfl,
     gP rfl _ w, ((even_two_mul r).mul_right 1).neg_one_pow, one_zsmul,
     dM (P _) rfl _ (by omega), <- dM rfl _ (by omega) _, L]; simp [aY]
   exact jF bF (fun q => ⟨⟨(G q · y), fun _ _ => by simp [G, add_comp]⟩, fun _ _ => by
    simp [G, smul_comp]⟩) (fun c d q r s e _ _ => by
    dsimp [G]; rw [l c d (C (2 * r) y _) (C (2 * s) y _) (e : _ = 2 * q + 1 + 1), l y d, l c y]
    erw [O]; simp [A]) (fun i => funext fun q => by
     have s q : a (single i 1) y q = singleDivPow bF i j q := by
      induction q with | zero => rfl | succ _ T =>
       change G _ _ y (a _ y _) = _; simp [G, <- eC, y, singleDivPow, T]
     change V (a _ y 1) q = a _ y q; simpa [V, s, dv.2.1] using congrArg (V · q)
      (ck bF (single ![i, j] 1))) f) g
 induction z using induction_linear generalizing m with
 | zero => cases m <;> simp [dv.1, ar, aJ]
 | add _ _ p q => simp [bw, aG, a8, p, q]
 | single w =>
  let p t := normProj bF (φ (bE (some (w t))))
  have S q : ab φ bE bF _ (singleDivPow bE (w 0) (w 1) q) = a (p 0) (p 1) q := by
   induction q with | zero => exact ar φ bE bF | succ _ T =>
    rw [singleDivPow]; exact (eT ..).trans ((congrArg _ (eT ..)).trans (by
     erw [T]; simp only [f5, a, G, <- eC]; rfl))
  rw [dv.2.1, bc, map_pow, S, <- congrFun (H ..) m, <- bO]
  simp only [ab, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk]; congr 2
  change C 1 _ (C 0 _ b) = _; simp only [<- eC, p, <- f5, b, <- bt bF 1 ![],
   ah, aF]; exact congrArg _ (fy _ _ rfl rfl)
end
private def de (F) := F × F
section
variable {k F ι : Type u} [Field k]
section
variable [CommRing F] [Algebra k F] (b : Basis (Option ι) k F) (hb : b none = 1)
include hb
private lemma jf {r m} (R : r < 2 * m) (w : Fin r -> F) : ∃ (I : _)
 (J : Basis (Option I) k _) (_ : J none = 1), ∀ Z ∈ normCycles J 2, normDivPow b
 (ab (aeval w) J b 2 Z) m ∈ range (normDiff b (2 * m)) := by
 let P := MvPolynomial (Fin r) k; let E := EnvelopingAlgebra k P; let S n := MvPolynomial (Fin n) P
 let l : E ≃ₐ[k] S r := (algebraTensorAlgEquiv k P).restrictScalars k
 let f n : S r →ₐ[P] S n := aeval fun j => if _ : r <= j.1 + n then X ⟨j.1 + n - r, by omega⟩
  else C (X j); let g n := (f n).toRingHom.comp l.toRingHom; let c n := compHom (S n) (g n)
 have B d : ∀ n, r = n + d -> ∃ K : @FreeRes E _ _ _ (c n), ∀ i, d < i -> IsEmpty (K.idx i) := by
  induction d with
  | zero =>
  intro n L; subst L; let _ := c r
  have D s : s • (1 : S r) = l s := (mul_one _).trans
   (AlgHom.congr_fun (algHom_ext fun _ => by simp [f]; rfl : f r = .id P _) _)
  exact ⟨⟨fun | 0 => PUnit | _ + 1 => PEmpty, fun _ => 0, linearCombination E fun _ => 1,
   fun _ => rfl, rfl, fun y => ⟨single ⟨⟩ (l.symm y), by simp [D]⟩,
   fun x q => ⟨0, Finsupp.ext fun u => l.injective (by
    rw [(Finsupp.ext fun | ⟨⟩ => by cases u; simp : x = single u (x u))] at q
    simpa [D] using q.symm)⟩, fun _ _ _ => ⟨0, Finsupp.ext isEmptyElim⟩⟩,
   fun | 0, _ => by omega | _ + 1, _ => inferInstance⟩
  | succ d M =>
  intro n _; obtain ⟨K, p⟩ := M (n + 1) (by omega); let _ := c (n + 1); let _ := c n
  let e := finSuccEquiv P n; let o : Fin r := ⟨d, by omega⟩; let a : S n := C (X o)
  let t := l.symm (X o - C (X o)); let v := ((Polynomial.aeval a).restrictScalars P).comp e.toAlgHom
  have A : e (g _ t) = .X - .C a := by
   dsimp [g, t, f]; rw [l.apply_symm_apply, map_sub, aeval_X, dif_pos (by dsimp [o]; omega),
    aeval_C, map_sub, (Fin.ext (by dsimp [o]; omega) : ⟨_, _⟩ = (0 : Fin _)), finSuccEquiv_X_zero,
    e.commutes]; rfl
  have G := AlgHom.congr_fun (show v.comp (f _) = f n from algHom_ext fun j => by
   simp only [AlgHom.comp_apply, f, aeval_X]; split_ifs <;> [
    (rw [(Fin.ext (by dsimp; omega) : ⟨j.1 + _ - r, _⟩ = Fin.succ ⟨j.1 + n - r, by omega⟩)]
     change Polynomial.aeval a (e (X _)) = _; rw [finSuccEquiv_X_succ]; simp; rfl);
    (rw [(Fin.ext (by dsimp; omega) : ⟨j.1 + _ - r, _⟩ = (0 : Fin _)),
     (Fin.ext (by dsimp [o]; omega) : j = o)]; simp [v, e, a, finSuccEquiv_X_zero]); omega;
     exact v.commutes _]); have q x : t • x = g (n + 1) t * x := rfl
  exact ⟨K.cone (lsmul E _ t) (fun _ _ h => e.injective (mul_left_cancel₀
    (Polynomial.monic_X_sub_C a).ne_zero (by
     simpa only [lsmul_apply, q, map_mul, A] using congrArg e h))) ⟨⟨v, v.map_add⟩, fun s x => by
    change v (g _ s * x) = _ * v x; rw [map_mul]; exact congrArg (· * v x) (G _)⟩
   (fun y => ⟨e.symm (.C y), by simp [v]⟩) (fun x => ⟨fun h =>
    let ⟨u, O⟩ := Polynomial.dvd_iff_isRoot.2 (by simpa [v] using h : (e x).IsRoot a)
    ⟨e.symm u, e.injective (by rw [lsmul_apply, q, map_mul, A, e.apply_symm_apply, <- O])⟩,
    fun ⟨_, N⟩ => by simp [<- N, q, v, A]⟩),
   fun | 0, _ => by omega | i + 1, _ => @instIsEmptySum _ _ (p _ (by omega)) (p i (by omega))⟩
 obtain ⟨K, p⟩ := B r 0 (zero_add r).symm; let _ := dH k P; let _ := c 0
 let e := isEmptyAlgEquiv P (Fin 0)
 have H := AlgHom.congr_fun (show ((e.toAlgHom.comp (f 0)).restrictScalars k).comp l.toAlgHom =
  Algebra.TensorProduct.lmul' k from Algebra.TensorProduct.ext
   (algHom_ext fun _ => by dsimp [l]; rw [algebraTensorAlgEquiv_tmul]; simp)
   (algHom_ext fun j => by
    dsimp [l, f]; rw [<- algebraTensorAlgEquiv_symm_X, AlgEquiv.apply_symm_apply, aeval_X,
     dif_neg j.2.not_ge, C_eq_algebraMap, e.commutes, one_mul]; rfl))
 let W : FreeRes E P := ⟨K.idx, K.d, comp ⟨⟨e, e.map_add⟩, fun s x => by
   change e (g 0 s * x) = _ * e x; rw [map_mul]; exact congrArg (· * e x) (H s)⟩ K.ε, K.d_comp_d,
  by simp [comp_assoc, K.ε_comp_d], e.surjective.comp K.ε_surj,
  fun _ q => K.exact_zero _ (e.injective (by simpa using q)), K.exact_succ⟩
 obtain ⟨_, J, Q⟩ := exists_normBasis k P; refine ⟨_, J, Q, fun Z hZ => ?_⟩
 let _ : Subsingleton (K.idx _ →₀ P) := ⟨fun _ _ => Finsupp.ext (p _ R).elim⟩
 obtain ⟨u, O⟩ := (Quotient.mk_eq_zero _).1 (((W.homEquiv (c5 J Q) P _).trans
  (bX J Q _)).symm.injective (elim _ _) :
   ae J _ ((normDivPow_cycle J Q Z).2 hZ m) = 0)
 exact ⟨_, (aQ _ _ Q _ hb _ u).symm.trans
  ((congrArg _ O).trans (cd _ _ Q _ hb Z m))⟩
private lemma bY (u v) {m} (hm : 2 <= m) :
 normDivPow b (normExtChain b _ ![u, v]) m ∈ range (normDiff b (2 * m)) := by
 rcases jf b hb (by omega : _ < 2 * m) ![u, v] with ⟨_, a, c, g⟩
 have f i : aeval ![u, v] ∘ ![X (R := k) i] = ![![u, v] i] := funext fun j => by fin_cases j; simp
 simpa only [normExtChain, tailTuple, aG, a8,
  bj _ _ c _ hb, ar, f] using g _ (av a c X)
private lemma bS (η) : ∀ {m}, 1 <= m ->
 normDivPow b (normDiff b 2 η) m ∈ range (normDiff b (2 * m)) := by
 have c x := (normDivPow_cycle b hb _).2 (aU b hb 2 ⟨x, rfl⟩)
 classical
 intro m _; induction η using induction_linear generalizing m with
 | zero => cases m <;> [omega; simp [aJ]]
 | add x y p q => rw [map_add, bw]; exact sum_mem fun a _ => js (iO a.2) (by
  cases a.1 <;> [exact iM b hb (c x _) (q (by omega)); exact jv b hb (p (by omega)) (c y _)])
 | single w r =>
  rcases m with _ | _ | a; · omega
  · exact (ck b _).symm ▸ ⟨_, rfl⟩
  rcases jf b hb (by omega : _ < 2 * (a + 2)) (b ∘ some ∘ w) with ⟨_, d, e, g⟩
  rw [<- smul_single_one w r, map_smul, bO]; refine smul_mem _ _ ?_
  simpa only [aQ _ _ e _ hb, bj _ _ e _ hb, (funext (aeval_X _) :
   aeval _ ∘ X = _), gI] using g _ (aU _ e 2
    ⟨normChainGen d 3 1 X, rfl⟩)
end
variable [Field F] [Algebra k F]
private lemma b0 {p} [hp : Fact p.Prime] [CharP k p] [CharP F p]
 (A) (b : Basis (Option ι) k F) (hb : b none = 1) (f : barCocycles k F 2)
 (hfn : IsNormCochain _ _ _ f.1) (hsym : ∀ x y, f.1 ![x, y] = f.1 ![y, x])
 (hcoc : ∀ x y z, x * f.1 ![y, z] - f.1 ![x * y, z] + f.1 ![x, y * z] - z * f.1 ![x, y] = 0)
 (hδ_rel : ∀ r, ∑ a ∈ (b₁Coeff A r).support, algebraMap k F (pMonom A.b₀ a.1) * normPair b 2
 f.1 (cartierElemChain b p (b₁Coeff A r a)) = 0) : f.1 ∈ barCoboundaries k F 2 := by
 classical
 let o := algebraMap k F; let B := A.fBasis; let w := B.basis; have H := hp.out
 have G c y : f.1 ![o c, y] = 0 := by
  rw [fy ![o c, y] (update ![1, y] 0 (c • 1)) (Algebra.algebraMap_eq_smul_one c) rfl,
   f.1.map_update_smul, (fy _ _ rfl rfl : _ = ![1, y]), hfn _ 0 rfl, smul_zero]
 let n (a c : de F) : de F := (a.1 * c.1, a.1 * c.2 + c.1 * a.2 + f.1 ![a.1, c.1])
 have d {a c : de F} : a.1 = c.1 -> a.2 = c.2 -> a = c := Prod.ext
 have J a c : n a c = n c a := d (mul_comm ..) (by dsimp [n]; rw [hsym a.1]; ring)
 have Y a : n (1, 0) a = a := d (one_mul _) (by simpa [n] using G 1 _)
 have Z a : n (0, 0) a = (0, 0) := d (zero_mul _) (by simpa [n] using G 0 _)
 have E (a c e : de F) : n a (c.1 + e.1, c.2 + e.2) = ((n a c).1 + (n a e).1, (n a c).2 +
  (n a e).2) := d (mul_add ..) (by
   have u t := fy ![a.1, t] (update ![a.1, c.1] 1 t) rfl rfl
   dsimp [n]; rw [u (c.1 + e.1), f.1.map_update_add, <- u, <- u]; ring)
 let _ : CommRing (de F) := { Prod.instAddCommGroup with
  one := (1, 0), mul := n, mul_comm := J, one_mul := Y, zero_mul := Z, left_distrib := E
  mul_one a := (J ..).trans (Y a), mul_zero a := (J ..).trans (Z a)
  right_distrib a c e := (J ..).trans ((E e a c).trans (by rw [J e a, J e c]; rfl))
  mul_assoc a c e := d (mul_assoc ..) (by
   change (n (n a c) e).2 = (n a (n c e)).2; dsimp [n]; linear_combination -hcoc a.1 c.1 e.1) }
 let L : de F →+* F := ⟨⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
 let j (x : F) : de F := (x, 0)
 let W : k →+* de F := ⟨⟨⟨fun c => (o c, 0), d o.map_one rfl⟩, fun _ _ => d (map_mul ..)
  (by change (0 : F) = _ + _; simp [G])⟩, d o.map_zero rfl,
  fun _ _ => d (map_add ..) (add_zero 0).symm⟩
 have _ := charP_of_injective_ringHom (fun _ _ (h : W _ = _) => o.injective (congrArg L h)) p
 have I x m : j x ^ (m + 1) = (x ^ (m + 1), ∑ l ∈ Ico 1 (m + 1), x ^ (m - l) * f.1 ![x, x ^ l]) :=
  by induction m with | zero => exact (pow_one (j x)).trans (by simp [j]; rfl) | succ m h =>
   refine ((pow_succ (j x) _).trans (congrArg (· * j x) h)).trans (d (pow_succ ..).symm ?_)
   change _ * 0 + x * _ + f.1 ![_, x] = _
   simpa [sum_Ico_succ_top m.succ_pos, Finset.mul_sum, hsym _ x] using sum_congr rfl fun _ g => by
    rw [<- mul_assoc, <- pow_succ', Nat.sub_add_comm (Nat.le_of_lt_succ (mem_Ico.1 g).2)]
 have y (a : de F) : a ^ p = j a.1 ^ p := by
  let z : de F := (0, a.2)
  conv_lhs => rw [(d (add_zero _).symm (zero_add _).symm : a = j a.1 + z)]
  rw [add_pow_char, <- sub_add_cancel H.two_le, pow_add z, sq,
   (d (zero_mul _) (by change _ + _ = (0 : F); simpa [z] using G 0 0) : z * z = 0), mul_zero,
   add_zero, sub_add_cancel H.two_le]
 let P := pthPowerSubfield F p; let M := pMonom (j ∘ B.val); let S (c : P) := j (pthRoot c) ^ p
 have Q {c} {u : de F} (h : u.1 ^ p = c.1) : S c = u ^ p :=
  (congrArg (j · ^ p) (frobenius_inj F p ((aB c).trans h.symm))).trans (y u).symm
 let R : P →+* de F := ⟨⟨⟨S, by simpa using Q (u := 1) (one_pow p)⟩, fun _ _ =>
  (Q (u := j _ * j _) (by change (_ * _ : F) ^ p = _; simp [j, mul_pow,
   aB])).trans (mul_pow ..)⟩, by simpa [H.ne_zero] using Q (u := 0) (zero_pow H.ne_zero),
  fun _ _ => by change j (pthRoot _) ^ p = _; rw [di,
   (d rfl (add_zero 0).symm : j _ = j _ + j _), add_pow_char]⟩
 let _ := R.toAlgebra; let D : F →ₗ[P] _ := w.constr ℕ (M ·.1); let m := pMonom B.val
 have N {a} (h : IsPExp p a) : D (m a) = M a := by
  simpa [D, w, B.basis_apply] using w.constr_basis ℕ (M ·.1) ⟨a, h⟩
 have r a : L (M a) = m a := by simp [M, m, pMonom, Finsupp.prod, map_pow]; rfl
 have X x y : D (x * y) = D x * D y := by
  rw [<- w.linearCombination_repr x, <- w.linearCombination_repr y]
  simp only [linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum,
   smul_mul_smul_comm, map_smul, w, B.basis_apply]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => congrArg (_ • ·) (by
   let d := dy p (u.1 + v.1); rw [N u.2, N v.2, <- bz, bg p]
   change D ((⟨m d ^ p, _, rfl⟩ : P) • _) = _; rw [map_smul, Algebra.smul_def,
    N (bV H.pos _), (Q (congrArg (· ^ p) (r d)) : algebraMap _ _ _ = _),
    <- bg p, bz])
 let s : F →+* de F := ⟨⟨⟨D, (congrArg D (a9 _).symm).trans
  ((N fun _ => H.pos).trans (a9 _))⟩, X⟩, D.map_zero, D.map_add⟩
 have U : ∀ x, (s x).1 = x := LinearMap.congr_fun (show (⟨⟨L ∘ D, by simp⟩, fun a x => by
  dsimp; rw [D.map_smul, Algebra.smul_def, L.map_mul]; exact congrArg (· * _)
   ((L.map_pow _ p).trans (aB a))⟩ : F →ₗ[P] F) = .id from w.ext fun u => by
   dsimp; rw [B.basis_apply, N u.2, r])
 have V x y : (s (x * y)).2 = x * (s y).2 + y * (s x).2 + f.1 ![x, y] := by
  rw [map_mul]; change (n (s x) (s y)).2 = _; simp only [n, U]
 let K := W.eqLocus (s.comp o)
 have O {c} : c ∈ K ↔ (s (o c)).2 = 0 := ⟨(congrArg (·.2) ·.symm), (d (U _).symm ·.symm)⟩
 have q {I} {v : I -> k} (h : ∀ i, v i ∈ K) (a : I →₀ ℕ) : pMonom v a ∈ K :=
  prod_mem fun i _ => pow_mem (h i) (a i)
 have t i : A.b₀ i ∈ K := show j _ = D _ by simpa [M, m, aK, B, A.fBasis_val] using (N
  (a := single (.inl i) 1) fun q => by by_cases g : q = .inl i <;> simp [g, H.one_lt, H.pos]).symm
 have C x : (s (x ^ p)).2 = ∑ l ∈ Ico 1 p, x ^ (p - 1 - l) * f.1 ![x, x ^ l] := by
  have h := congrArg (·.2) (I x (p - 1)); rw [map_pow, y, U]; rwa [sub_add_cancel H.one_le] at h
 have e r : A.b₁ r ∈ K := O.2 (by
  rw [b7 A r, Finsupp.sum, map_sum]; exact (map_sum (AddMonoidHom.snd F F) _ _).trans
   ((sum_congr rfl fun a _ => by dsimp; rw [mul_comm, show pMonom _ _ = o (pMonom A.b₀ a.1) by
    simp [pMonom, Finsupp.prod, o], V, O.1 (q t a.1), G, C]; simp [o, cartierElemChain,
     aH _ hb hfn]).trans (hδ_rel r)))
 have z c : (s (o c)).2 = 0 := O.1 (by
  let g := A.kBasis.basis; rw [<- g.linearCombination_repr c, linearCombination_apply, Finsupp.sum]
  exact sum_mem fun i _ => mul_mem (let ⟨_, u⟩ := (g.repr c i).2; O.2 (by
   rw [<- u]; change (s (o (_ ^ p))).2 = 0; rw [map_pow, C]; simp [G]))
   (by simpa [g, A.kBasis.basis_apply, A.kBasis_val] using q (Sum.rec t e) _))
 exact ⟨⟨fun v => -(s (v 0)).2, fun _ i x _ => by
   rw [elim i 0]; simp only [Function.update_self]; rw [map_add]
   exact neg_add ((s x).2) _, fun _ i _ _ => by
   rw [elim i 0]; simp only [Function.update_self, Algebra.smul_def, V]
   rw [z, G]; ring⟩, MultilinearMap.ext fun v => by
   rw [fy v ![v 0, v 1] rfl rfl, bi]; dsimp
   linear_combination V (v 0) (v 1)⟩
private lemma b5 (b : Basis (Option ι) k F) (hb : b none = 1) (n z)
 (hz : z ∈ normCycles b n) : ∃ (E : IntermediateField k F) (S : Finset E) (ιE : Type u)
 (bE : Basis (Option ιE) k E) (_ : bE none = 1) (zE : _), adjoin k (S : Set E)
 = ⊤ ∧ zE ∈ normCycles bE n ∧ ab E.val bE b n zE - z ∈ range (normDiff b n) := by
 classical
 let c := z.support.biUnion fun u => insert (z u) (univ.image (b ∘ some ∘ u))
 let E := adjoin k (c : Set F); obtain ⟨I, a, o⟩ := exists_normBasis k E
 obtain ⟨_, B, s⟩ : ∃ (J : _) (B : Basis (Option (I ⊕ J)) k F), ∀ q, B (q.map .inl) =
  (a q).1 := ⟨_, (Basis.sumExtend (a.linearIndependent.map' E.val.toLinearMap
  (ker_eq_bot.2 E.val.injective))).reindex ⟨Sum.rec (Option.map .inl) (some ∘ .inr),
  Option.rec (.inl none) (Sum.rec (.inl ∘ some) .inr), by rintro ((_ | _) | _) <;> rfl,
  by rintro (_ | _ | _) <;> rfl⟩, fun q => (Basis.reindex_apply ..).trans
  ((Basis.reindex_apply ..).trans ((congrFun (Basis.coe_extend _) _).trans (by cases q <;> rfl)))⟩
 let d {x} (h : x ∈ c) : E := ⟨x, subset_adjoin k _ h⟩
 let r {x} (u : z.support) h := d (x := x) (mem_biUnion.2 ⟨_, u.2, h⟩)
 let w := ∑ u ∈ z.support.attach, normChainGen a n (r u (mem_insert_self ..)) fun t =>
  r u (mem_insert_of_mem (mem_image_of_mem _ (mem_univ t)))
 have f {T} (i : Basis (Option T) k F) (j : i none = 1) : ab E.val a i n w =
  ab (.id k F) b i n z := by
  conv_rhs => rw [ab, Finsupp.lsum_apply, Finsupp.sum, <- sum_attach]
  rw [map_sum]; exact sum_congr rfl fun _ _ => (jq E.val a o _ j ..).trans
   (by simp [normChainGen]; rfl)
 let S := c.attach.image (d ·.2); refine ⟨_, S, I, a, o, w, eq_top_iff.2 fun x _ => ?_, ?_, 0,
  by rw [f b hb, map_zero, eq_comm, sub_eq_zero]; exact (sum_congr fun i _ =>
   (congrArg (z i • ·) (gI i)).trans (smul_single_one ..)).trans z.sum_single⟩
 · rcases (adjoin_le_iff.2 fun _ m => ⟨d m, subset_adjoin k _ (mem_image.2 ⟨⟨_, m⟩, mem_attach ..,
    rfl⟩), rfl⟩ : E <= (adjoin k ↑S).map E.val) x.2 with ⟨_, h, q⟩; rwa [Subtype.ext q.symm]
 · cases n with | zero => exact mem_top | succ m =>
  have e : B none = 1 := (s none).trans (by simp [o])
  refine Finsupp.ext fun u => ?_; by_cases g : normDiff a m w u = 0; · exact g
  have H : ((normDiff a m w).sum fun v c => c.1 • normChainGen B m 1 fun t => (a (some (v t))).1) _
   = 0 := congrArg (· (Sum.inl ∘ u)) (show ab E.val a B m _ = 0 by
    rw [aQ _ _ o _ e, f B e, <- aQ (.id k F) _ hb _ e,
     (hz : normDiff b m z = 0), map_zero])
  simp [Finsupp.sum, finsetSum_apply, (show ∀ v : Fin m -> I, (fun t => (a (some (v t))).1) =
   B ∘ some ∘ (.inl ∘ v) from fun _ => funext fun _ => (s _).symm), gI, Finsupp.single_apply,
   Sum.inl_injective.comp_left.eq_iff, g] at H
end
end
section
open Finset Submodule Submodule.Quotient Finsupp KaehlerDifferential
private noncomputable abbrev i5 (α : Type u) : LinearOrder α :=
 @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel _)
private lemma lx {α : Type u} [LinearOrder α] (μ : α →₀ ℕ) :
  ((μ.support.sort (· ≤ ·)).map μ).sum = μ.sum fun _ a => a :=
 (((List.perm_ext_iff_of_nodup (sort_nodup _ _) (nodup_toList _)).mpr
  fun _ => (mem_sort _).trans mem_toList.symm).map μ).sum_eq.trans (sum_map_toList _ _)
private lemma jm {α : Type u} (f : Fin 1 -> α) : f = ![f 0] :=
 funext fun t => by rw [Subsingleton.elim t 0]; rfl
section
variable {k F ι : Type u} [Field k] [CommRing F] [Algebra k F] {b : Module.Basis (Option ι) k F}
private lemma dn (b : Module.Basis (Option ι) k F) {a c : ℕ} (e : a = c) (x : NormChain b a) :
 HEq (normChainCast b e x) x := by subst e; rw [aa]
private lemma kH (b : Module.Basis (Option ι) k F) {a c : ℕ} (e : a = c) :
 HEq (0 : NormChain b a) (0 : NormChain b c) := by subst e; rfl
private lemma lI {a c : ℕ} (e : a = c) {x : NormChain b a} {y : NormChain b c} (h : HEq x y) :
 HEq (-x) (-y) := by subst e; cases h; rfl
private lemma la {a c : ℕ} (e : a = c) (r : ℤ) {x : NormChain b a} {y : NormChain b c}
 (h : HEq x y) : HEq (r • x) (r • y) := by subst e; cases h; rfl
private lemma j6 {a c : ℕ} (e : a = c) (r : ℕ) {x : NormChain b a} {y : NormChain b c}
 (h : HEq x y) : HEq (r • x) (r • y) := by subst e; cases h; rfl
private lemma d2 {a a' c c' : ℕ} (ea : a = a') (ec : c = c') {x : NormChain b a}
  {x' : NormChain b a'} {y : NormChain b c} {y' : NormChain b c'} (hx : HEq x x') (hy : HEq y y') :
  HEq (normShuf b a c x y) (normShuf b a' c' x' y') := by
 subst ea; subst ec; cases hx; cases hy; rfl
private lemma gs {a c d : ℕ} (x : NormChain b a) (y : NormChain b c) (z : NormChain b d) :
  HEq (normShuf b a (c + d) x (normShuf b c d y z))
   (normShuf b (a + c) d (normShuf b a c x y) z) :=
 (heq_of_eq (normShuf_assoc b a c d x y z).symm).trans (dn b _ _)
private lemma li (b : Module.Basis (Option ι) k F) {a a' c : ℕ} (e : a = a') (x : NormChain b a)
  (y : NormChain b c) : normShuf b a' c (normChainCast b e x) y =
   normChainCast b (congrArg (· + c) e) (normShuf b a c x y) := by
 subst e; simp only [aa]
private lemma k6 (a c : ℕ) (x : NormChain b (2 * a)) (y : NormChain b c) :
  HEq (normShuf b (2 * a) c x y) (normShuf b c (2 * a) y x) := by
 have h := normShuf_comm b c (2 * a) y x
 rw [show (-1 : ℤ) ^ (c * (2 * a)) = 1 from Even.neg_one_pow ⟨c * a, by ring⟩, one_zsmul] at h
 exact (dn b _ _).symm.trans (heq_of_eq h)
private lemma i6 (M : ∀ m, Submodule F (NormHH b m)) (hb : b none = 1) {a c : ℕ} (e : a = c)
  {z : NormChain b a} {hz} (h : ae b z hz ∈ M a) :
  ae b (normChainCast b e z) (an b hb e hz) ∈ M c := by
 subst e; rwa [show ae b _ _ = ae b z hz from
  congrArg mk (Subtype.ext (aa b z))]
private lemma lV (z : NormChain b 2) (a c : ℕ) :
  HEq (normShuf b (2 * a) (2 * c) (normDivPow b z a) (normDivPow b z c))
   ((a + c).choose a • normDivPow b z (a + c)) := by
 let _ := i5 (Fin 2 -> ι); let dl := normDivPowList b z
 suffices H : ∀ L a c, normChainCast b (Nat.mul_add 2 a c).symm
   (normShuf b (2 * a) (2 * c) (dl L a) (dl L c)) = (a + c).choose a • dl L (a + c) by
  change HEq (normShuf b _ _ (dl _ a) (dl _ c)) (_ • dl _ _); rw [← H]; exact (dn b _ _).symm
 intro L; induction L with
 | nil =>
  rintro (_ | n) (_ | c)
  · change normChainCast b _ (normShuf b 0 0 (single Fin.elim0 1) (single Fin.elim0 1)) =
     (1 : ℕ) • single Fin.elim0 1
    rw [one_smul, am, ax, aa]
  · simp [dl, normDivPowList]
  · simp [dl, normDivPowList]
  · simp [dl, normDivPowList]
 | cons w R ih =>
  intro a c; let sd := singleDivPow b (w 0) (w 1)
  simp only [dl, normDivPowList, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  have ev (u v : ℕ) (_ : u < v + 1) : 2 * u + 2 * (v - u) = 2 * v := by omega
  have hp (i : Fin (a + 1)) (j : Fin (c + 1)) : normChainCast b (Nat.mul_add 2 a c).symm
    (normShuf b _ _ (z w ^ i.1 • normChainCast b (ev _ _ i.2) (normShuf b _ _ (sd i.1)
     (dl R (a - i.1)))) (z w ^ j.1 • normChainCast b (ev _ _ j.2) (normShuf b _ _ (sd j.1)
     (dl R (c - j.1))))) = ((i.1 + j.1).choose i.1 * (a + c - (i.1 + j.1)).choose (a - i.1)) •
     (z w ^ (i.1 + j.1) • normChainCast b (ev _ _ (by have := i.2; have := j.2; omega))
      (normShuf b _ _ (sd (i.1 + j.1)) (dl R (a + c - (i.1 + j.1))))) := by
   have hi := i.2; have hj := j.2
   simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul, ← pow_add]
   rw [map_smul, smul_comm (_ * _)]; refine congrArg (z w ^ _ • ·) (eq_of_heq (((dn b _ _).trans
    ((d2 (ev _ _ hi).symm (ev _ _ hj).symm (dn b _ _) (dn b _ _)).trans ?_)).trans
    (j6 (ev (i.1 + j.1) (a + c) (by omega)) _ (dn b _ _).symm)))
   refine ((dn b _ _).symm.trans (heq_of_eq (dO b ⟨(a - i.1) * (2 * j.1), by ring⟩
    (by omega : _ = 2 * a + 2 * c) (by omega : _ = 2 * a + 2 * c) (sd i.1) (dl R (a - i.1))
    (sd j.1) (dl R (c - j.1))))).trans ((dn b _ _).trans ((d2 (by omega) (by omega)
    ((dn b _ _).symm.trans (heq_of_eq (bJ b (w 0) (w 1) i.1 j.1)))
    ((dn b _ _).symm.trans (heq_of_eq (ih _ _)))).trans ?_))
   simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, ← mul_nsmul]
   rw [show a - i.1 + (c - j.1) = a + c - (i.1 + j.1) by omega]
   exact heq_of_eq (congrArg (· • _) (Nat.mul_comm _ _))
  have hv (t : Fin (a + c + 1)) : (a + c).choose a = ∑ i ∈ (range (a + 1)).filter
    fun i => i ≤ t.1 ∧ t.1 - i ≤ c, t.1.choose i * (a + c - t.1).choose (a - i) := by
   have := t.2; conv_lhs => rw [show a + c = t.1 + (a + c - t.1) by omega, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   refine (sum_subset (fun _ h => (mem_filter.mp h).1) fun i hi hn => ?_).symm
   have := mem_range.mp hi; by_cases h : i ≤ t.1
   · have : ¬t.1 - i ≤ c := fun u => hn (mem_filter.mpr ⟨hi, h, u⟩)
     rw [Nat.choose_eq_zero_of_lt (by omega : a + c - t.1 < a - i), mul_zero]
   · rw [Nat.choose_eq_zero_of_lt (by omega : t.1 < i), zero_mul]
  conv_lhs => enter [2, j, 2, i]; rw [hp i j]
  rw [show (∑ t : Fin (a + c + 1), (a + c).choose a • _) = ∑ t : Fin (a + c + 1),
   ∑ i ∈ (range (a + 1)).filter fun i => i ≤ t.1 ∧ t.1 - i ≤ c, _ from
   sum_congr rfl fun t _ => by rw [hv t, Finset.sum_smul], sum_sigma']
  conv_rhs => rw [sum_sigma']
  exact sum_bij (fun p _ => ⟨⟨p.2.1 + p.1.1, by have := p.1.2; have := p.2.2; omega⟩, p.2.1⟩)
   (fun p _ => mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_range.mpr p.2.2, Nat.le_add_right _ _,
    by have := p.1.2; have := p.2.2; dsimp only; omega⟩⟩)
   (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h; cases Fin.ext (eq_of_heq h2)
    cases Fin.ext (Nat.add_left_cancel (congrArg Fin.val h1)); rfl)
   (fun q hq => let ⟨h1, h2, h3⟩ := mem_filter.mp (mem_sigma.mp hq).2
    ⟨⟨⟨q.1.1 - q.2, by omega⟩, ⟨q.2, mem_range.mp h1⟩⟩, by simp,
     Sigma.ext (Fin.ext (Nat.add_sub_of_le h2)) (heq_of_eq rfl)⟩) fun _ _ => rfl
end
section
variable {k E F ιE ιF : Type u} [Field k] [CommRing E] [CommRing F] [Algebra k E] [Algebra k F]
 (φ : E →ₐ[k] F) {bE : Module.Basis (Option ιE) k E} (hE : bE none = 1)
 {bF : Module.Basis (Option ιF) k F} (hF : bF none = 1)
include hE hF in
private lemma j4 {m : ℕ} {w : NormChain bE m} (h : w ∈ normCycles bE m) :
  ab φ bE bF m w ∈ normCycles bF m := by
 cases m with
 | zero => trivial
 | succ m => exact ((aQ φ bE hE bF hF m w).symm.trans
   ((congrArg (ab φ bE bF m) h).trans (map_zero _)) : normDiff bF m _ = 0)
private lemma lh (m : ℕ) : ∃ g : NormHH bE m →ₗ[k] NormHH bF m,
  (∀ z hz, g (mk ⟨z, hz⟩) = mk ⟨ab φ bE bF m z, j4 φ hE hF hz⟩) ∧
   ∀ (r : E) q, g (r • q) = φ r • g q :=
 ⟨mapQ ((normBoundaries bE m).restrictScalars k) ((normBoundaries bF m).restrictScalars k)
  ⟨⟨fun w => ⟨_, j4 φ hE hF w.2⟩, fun _ _ => Subtype.ext (map_add _ _ _)⟩,
   fun r w => Subtype.ext (map_smul (ab φ bE bF m) r w.1)⟩
  fun _ ⟨u, hu⟩ => ⟨_, (aQ φ bE hE bF hF m u).symm.trans (congrArg _ hu)⟩,
  fun _ _ => rfl, fun r q => induction_on _ q fun a => (congrArg (normBoundaries bF m).mkQ
   (Subtype.ext (bc φ bE bF m r a.1))).trans
   (map_smul (normBoundaries bF m).mkQ (φ r) _)⟩
include hE hF in
private lemma lL (m : ℕ) : ∀ v : Fin m -> E,
  ab φ bE bF m (normExtChain bE m v) = normExtChain bF m (φ ∘ v) := by
 induction m with
 | zero => exact fun _ => ar φ bE bF
 | succ m ih =>
  intro v; dsimp only [normExtChain]
  rw [aG, a8, bj φ bE hE bF hF, ih]
  exact congrArg (normChainCast bF _) (congrArg (normShuf bF 1 m · _)
   (congrArg (normChainGen bF 1 1) (jm _)))
end
private lemma lw {E V : Type u} [Field E] [AddCommGroup V] [Module E V] (W : Submodule E V)
  {x : V} (hx : x ∉ W) : ∃ ψ : Module.Dual E V, (∀ y ∈ W, ψ y = 0) ∧ ψ ≠ 0 := by
 let B := Module.Basis.ofVectorSpace E (V ⧸ W)
 obtain ⟨i, hi⟩ := ne_iff.mp fun h : B.repr (W.mkQ x) = 0 =>
  hx ((Quotient.mk_eq_zero W).mp (B.repr.injective (h.trans (map_zero _).symm)))
 exact ⟨(B.coord i).comp W.mkQ, fun _ h => by simp [(Quotient.mk_eq_zero W).mpr h],
  fun h => hi (LinearMap.congr_fun h x)⟩
private lemma l2 {k F ι : Type u} [Field k] [Field F] [Algebra k F] [CharZero k]
  (b : Module.Basis (Option ι) k F) (hb : b none = 1) (n : ℕ) :
  (⊤ : Submodule F (NormHH b n)) ≤ span F (Set.range fun v : Fin n -> F =>
   ae b (normExtChain b n v) (av b hb v)) := by
 rintro q -; refine induction_on _ q fun ⟨z, hz⟩ => ?_
 obtain ⟨E, S, _, bE, hE, zE, hS, hzE, hdf⟩ := b5 b hb n z hz
 obtain ⟨hΩ, hH⟩ := cv #S k E S rfl hS
 let _ := hΩ; let _ := (hH n).1; let d := Module.finrank E (Ω[E ⁄ k])
 have hm : ae bE zE hzE ∈ span E (Set.range fun v : Fin n -> E =>
   ae bE (normExtChain bE n v) (av bE hE v)) := by
  by_contra hn; obtain ⟨ψ, hψ, hne⟩ := lw _ hn; let eD := barHHEquivDualNormHH bE hE n
  obtain ⟨f, hfn, hfc⟩ := ba bE hE n (eD.symm ψ)
  have h1 := eD.apply_symm_apply ψ; rw [← hfc] at h1
  have hc0 : barHHToAltForm k E n (eD.symm ψ) = 0 := bf fun v => by
   rw [← hfc, show barHHToAltForm k E n _ = barCocycleToAltForm f from rfl,
    aE, ← au bE hE hfn]
   exact ((iP bE hE f.2 hfn ⟨_, _⟩).symm.trans
    (LinearMap.congr_fun h1 _)).trans (hψ _ (subset_span ⟨v, rfl⟩))
  let _ : LinearOrder (ULift.{u} (Fin d)) := LinearOrder.lift' ULift.down ULift.down_injective
  let eA := LinearEquiv.ofBijective (altFormToSeries ((Module.finBasis E (Ω[E ⁄ k])).reindex
   Equiv.ulift.symm) n) (altFormToSeries_bijective _ n)
  have _ : FiniteDimensional E (ExteriorSeriesTerm E (ULift.{u} (Fin d)) n) := by
   dsimp only [ExteriorSeriesTerm]; infer_instance
  let _ := eA.symm.finiteDimensional
  have hr := LinearMap.finrank_range_add_finrank_ker (barHHToAltForm k E n)
  rw [LinearMap.range_eq_top.mpr (a6 k E n), finrank_top, eA.finrank_eq,
   Module.finrank_pi (R := E), Fintype.card_congr
    ({ toFun := fun S => ⟨S.1.map Equiv.ulift.toEmbedding,
        mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans S.2⟩⟩
       invFun := fun T => ⟨T.1.map Equiv.ulift.symm.toEmbedding,
        (card_map _).trans (mem_powersetCard.mp T.2).2⟩
       left_inv := fun _ => Subtype.ext (by ext ⟨_⟩; simp)
       right_inv := fun _ => Subtype.ext (by ext; simp) } :
     {S : Finset (ULift.{u} (Fin d)) // #S = n} ≃ (univ : Finset (Fin d)).powersetCard n),
   Fintype.card_coe ((univ : Finset (Fin d)).powersetCard n), card_powersetCard, card_fin] at hr
  have hle : Module.finrank E (BarHH k E n) ≤ d.choose n := (hH n).2
  have hk : d.choose n + Module.finrank E (LinearMap.ker (barHHToAltForm k E n)) =
   Module.finrank E (BarHH k E n) := hr
  exact hne ((eD.apply_symm_apply ψ).symm.trans (by
   rw [show eD.symm ψ = 0 from (Submodule.eq_bot_iff _).mp (finrank_eq_zero.mp
    (Nat.le_zero.mp (Nat.le_of_add_le_add_left (a := d.choose n)
     (hk.le.trans (hle.trans (Nat.add_zero _).symm.le))))) _ hc0]; exact eD.map_zero))
 obtain ⟨g, hgm, hgs⟩ := lh E.val hE hb n
 rw [show (mk ⟨z, hz⟩ : NormHH b n) = g (ae bE zE hzE) from
  (eq_of_sub_eq_zero ((Quotient.mk_eq_zero (normBoundaries b n)).mpr hdf)).symm.trans
   (hgm zE hzE).symm]
 exact span_induction (hx := hm) (fun _ ⟨v, hv⟩ => hv ▸ (hgm _ _).symm ▸ subset_span ⟨E.val ∘ v,
  congrArg mk (Subtype.ext (lL E.val hE hb n v).symm)⟩) (by simp)
  (fun _ _ _ _ a c => by simp [add_mem a c]) fun r _ _ a => by rw [hgs]; exact smul_mem _ _ a
section
variable {k F ι : Type u} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP k p]
 [CharP F p] (A : AdaptedPBasis k F p) (b : Module.Basis (Option ι) k F)
private lemma kh [LinearOrder A.J] (U : Finset A.J) (x : A.J) (hx : x ∉ U) (hm : ∀ y ∈ U, x < y) :
  HEq (normExtChain b #(insert x U) fun t => A.sJ ((insert x U).orderEmbOfFin rfl t))
   (normShuf b 1 #U (normChainGen b 1 1 ![A.sJ x])
    (normExtChain b #U fun t => A.sJ (U.orderEmbOfFin rfl t))) := by
 classical
 have hc := card_insert_of_notMem hx; let e0 := U.orderEmbOfFin rfl
 let fn : Fin (#U + 1) -> A.J := Fin.cases x fun t => e0 t
 have hf := (insert x U).orderEmbOfFin_unique (f := fn) hc
  (Fin.cases (mem_insert_self x U) fun t => mem_insert_of_mem (orderEmbOfFin_mem U rfl t))
  (Fin.cases (motive := fun i => ∀ j, i < j -> fn i < fn j)
   (Fin.cases (fun h => (lt_irrefl _ h).elim) fun t _ => hm _ (orderEmbOfFin_mem U rfl t))
   fun s => Fin.cases (fun h => (Fin.not_lt_zero s.succ h).elim)
    fun _ h => e0.strictMono (Fin.succ_lt_succ_iff.mp h))
 exact (fun m (em : m = #U + 1) (g : Fin m -> A.J) (he : ∀ i, g (i.cast em.symm) = fn i) => (by
  subst em; exact (dn b _ _).trans (heq_of_eq (congrArg₂ (normShuf b 1 #U · ·)
   (congrArg (normChainGen b 1 1) (funext fun t => by
    rw [Subsingleton.elim t 0]; exact congrArg A.sJ (he 0)))
   (congrArg (normExtChain b #U) (funext fun i => congrArg A.sJ (he i.succ))))) :
  HEq (normExtChain b m (A.sJ ∘ g)) _)) _ hc ((insert x U).orderEmbOfFin rfl) fun i => congrArg
  (· i) (((insert x U).orderEmbOfFin_unique hc (fun j => orderEmbOfFin_mem _ rfl (j.cast hc.symm))
   fun _ _ h => ((insert x U).orderEmbOfFin rfl).strictMono h).trans hf.symm)
private lemma l3 [LinearOrder A.J] (hb : b none = 1) (f : barCocycles k F 2)
  (hfn : IsNormCochain k F 2 f.1)
  (he : ∀ i j, i < j -> normPair b 2 f.1 (normExtChain b 2 ![A.sJ i, A.sJ j]) = 0)
  (hc : ∀ r, normPair b 2 f.1 (cartierModCycle A b r) = 0) : f.1 ∈ barCoboundaries k F 2 := by
 have h2 (u v : F) : ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) • f.1 (![u, v] ∘ σ) =
   f.1 ![u, v] - f.1 ![v, u] := (sum_congr rfl fun _ _ => (Units.smul_def _ _).symm).trans
  ((fA _).trans (congrArg₂ (· - ·) (congrArg f.1 (funext fun t => by fin_cases t <;> rfl))
   (congrArg f.1 (funext fun t => by fin_cases t <;> rfl))))
 have hp (u v) : barCocycleToAltForm f ![D k F u, D k F v] = f.1 ![u, v] - f.1 ![v, u] :=
  (congrArg (barCocycleToAltForm f) (funext fun t => by fin_cases t <;> rfl)).trans
   ((aE f ![u, v]).trans (h2 u v))
 have h0 : barCocycleToAltForm f = 0 :=
  (altFormToSeries_bijective (adaptedKaehlerBasis A) 2).1 (funext fun S =>
   let g := S.1.orderEmbOfFin S.2
   (congrArg (barCocycleToAltForm f) (funext (Fin.cases (aw A (g 0))
    fun s => by rw [Subsingleton.elim s 0]; exact aw A (g 1)))).trans
    ((hp _ _).trans ((h2 _ _).symm.trans ((au b hb hfn _).symm.trans
     (he (g 0) (g 1) (g.strictMono Fin.zero_lt_one))))))
 have hs (x y) : f.1 ![x, y] = f.1 ![y, x] :=
  sub_eq_zero.mp ((hp x y).symm.trans (congrArg (fun α : AltForm F _ 2 => α _) h0))
 refine b0 A b hb f hfn hs (c8 f) fun r => ?_
 have hr := hc r; unfold cartierModCycle at hr
 have hz (u v) : normPair b 2 f.1 (normExtChain b 2 ![u, v]) = 0 :=
  (au b hb hfn _).trans ((h2 u v).trans (sub_eq_zero.mpr (hs u v)))
 have : normPair b 2 f.1 (cartierCycle A b r) = 0 := by split_ifs at hr <;> simpa [hz] using hr
 simpa [cartierCycle, Finsupp.sum, Algebra.smul_def] using this
private lemma lX (hb : b none = 1) (x : F) : ∃ (T : Finset A.J) (c : A.J -> F),
  bo b hb x = ∑ j ∈ T, c j • bo b hb (A.sJ j) := by
 let g (u : F) := normChainGen b 1 1 ![u]
 let δ : Derivation k F (NormHH b 1) :=
  { toFun := bo b hb
    map_add' := fun _ _ => congrArg mk (Subtype.ext (Finsupp.ext fun _ => by
     simp [normChainGen, aj]))
    map_smul' := fun r u => congrArg mk (Subtype.ext ((Finsupp.ext fun _ => by
     simp only [g, normChainGen, one_smul, mapRange_apply, aj, Fin.prod_univ_one,
      Matrix.cons_val_zero, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] :
     g (r • u) = algebraMap k F r • g u).trans (IsScalarTower.algebraMap_smul F r _)))
    map_one_eq_zero' := (Quotient.mk_eq_zero _).mpr ⟨0, (map_zero _).trans
     (Finsupp.ext fun _ => by simp [normChainGen, aj, bW b hb]).symm⟩
    leibniz' := fun u v => by
     have hd := bq b hb ![u, v]; rw [Fin.sum_univ_one, jm (tailTuple _),
      jm (initTuple _), jm (contractTuple (0 : Fin 1) _)] at hd
     simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Matrix.cons_val_zero, tailTuple,
      initTuple, contractTuple, Fin.succ_zero_eq_one, Fin.castSucc_zero, lt_irrefl, if_false,
      if_true, Matrix.cons_val_one, show (-1 : ℤ) ^ (1 + 1) = 1 from rfl, one_smul,
      show (![u, v] : Fin 2 -> F) (Fin.last 1) = v from rfl,
      show ∀ a w, normChainGen b 1 a ![w] = a • g w from fun _ _ => by simp [g, normChainGen]] at hd
     exact (eq_of_sub_eq_zero ((Quotient.mk_eq_zero (normBoundaries b 1)).mpr
      ⟨normChainGen b 2 1 ![u, v], by
      change normDiff b 1 _ = (u • g v + v • g u) - g (u * v)
      rw [hd, add_assoc, add_comm (-_) (v • _), ← add_assoc, ← sub_eq_add_neg]⟩)).symm }
 let r := (adaptedKaehlerBasis A).repr (D k F x)
 refine ⟨r.support, r, (δ.liftKaehlerDifferential_comp_D x).symm.trans ?_⟩
 conv_lhs => rw [← (adaptedKaehlerBasis A).linearCombination_repr (D k F x)]
 simp only [linearCombination_apply, Finsupp.sum, map_sum, map_smul, aw,
  δ.liftKaehlerDifferential_comp_D]; rfl
variable [LinearOrder A.J]
private lemma lU (S : Finset A.J) (hq) :
  thetaCycle A b #S ⟨(S, 0), hq⟩ = normExtChain b #S fun t => A.sJ (S.orderEmbOfFin rfl t) :=
 eq_of_heq ((dn b _ _).trans (by
  let _ := i5 A.I₁; have hL : ((0 : A.I₁ →₀ ℕ).support.sort (· ≤ ·)) = [] := by simp
  exact (d2 rfl (by simp) HEq.rfl (by rw [hL]; rfl)).trans
   (heq_of_eq (ay b #S _))))
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
private lemma lm (hb : b none = 1) (μ : A.I₁ →₀ ℕ) :
  ∀ L, cartierDivProdList A b μ L ∈ normCycles b (2 * (L.map μ).sum)
 | [] => trivial
 | r :: rs => an b hb _ (ai b hb
   ((normDivPow_cycle b hb _).2 (lF A b hb 0 r).1 (μ r)) (lm hb μ rs))
private lemma lW (hb : b none = 1) (j : A.J) {m : ℕ} (q : ExtPolyIdx A.J A.I₁ m) :
  bQ b hb 1 m (bo b hb (A.sJ j)) (thetaClass A b hb m q) ∈
   span F (Set.range (thetaClass A b hb (1 + m))) := by
 classical
 let g (i : A.J) := normChainGen b 1 1 ![A.sJ i]
 let ex (S : Finset A.J) := normExtChain b #S fun t => A.sJ (S.orderEmbOfFin rfl t)
 have hi (S : Finset A.J) : (j ∈ S -> normShuf b 1 #S (g j) (ex S) = 0) ∧
   (j ∉ S -> ∃ ε : ℤ, HEq (normShuf b 1 #S (g j) (ex S)) (ε • ex (insert j S))) :=
  induction_on_min S ⟨fun h => (notMem_empty j h).elim, fun _ => ⟨1, by
   rw [one_zsmul]; exact (kh A b ∅ j (notMem_empty j) (by simp)).symm⟩⟩ fun a T hm ih => by
   have ha : a ∉ T := fun h => (hm a h).false; have hT := kh A b T a ha hm
   rcases lt_trichotomy j a with h | rfl | h
   · have hj : j ∉ insert a T := fun s => (mem_insert.mp s).elim h.ne fun t => (h.trans (hm _ t)).ne
      rfl
     exact ⟨fun s => (hj s).elim, fun _ => ⟨1, by rw [one_zsmul]; exact (kh A b _ j hj fun y hy =>
      (mem_insert.mp hy).elim (· ▸ h) fun t => h.trans (hm y t)).symm⟩⟩
   · refine ⟨fun _ => eq_of_heq ((d2 rfl (by simp [ha, add_comm]) HEq.rfl hT).trans
      ((gs _ _ _).trans ?_)), fun s => (s (mem_insert_self j T)).elim⟩
     have hs := bs b 0 0 (A.sJ j) (A.sJ j) (single Fin.elim0 1) (single Fin.elim0 1)
     have hg : g j = ah b 0 (A.sJ j) (single Fin.elim0 1) := by
      rw [ah, ← bt b 1 Fin.elim0, aF]
      exact congrArg (normChainGen b 1 1) (jm _)
     rw [← hg, pow_one, neg_one_zsmul, am, ay, aa,
      aa, add_neg_cancel] at hs
     rw [show normShuf b 1 1 (g j) (g j) = 0 from hs, map_zero, LinearMap.zero_apply]
     exact kH b (by rw [card_insert_of_notMem ha]; omega)
   · have hc := normShuf_comm b 1 1 (g a) (g j)
     rw [aa, pow_one, neg_one_zsmul] at hc
     have st : HEq (normShuf b 1 #(insert a T) (g j) (ex (insert a T)))
       (-normShuf b 1 (1 + #T) (g a) (normShuf b 1 #T (g j) (ex T))) := by
      refine (d2 rfl (by simp [ha, add_comm]) HEq.rfl hT).trans ((gs _ _ _).trans ?_)
      rw [hc, map_neg, LinearMap.neg_apply]; exact lI (by omega) (gs (g a) (g j) (ex T)).symm
     refine ⟨fun hj => eq_of_heq (st.trans ?_), fun hj => ?_⟩
     · rw [ih.1 ((mem_insert.mp hj).resolve_left h.ne'), map_zero, neg_zero]
       exact kH b (by rw [card_insert_of_notMem ha]; omega)
     · have hja : j ∉ T := mt mem_insert_of_mem hj; obtain ⟨ε, hε⟩ := ih.2 hja
       refine ⟨-ε, st.trans ?_⟩; rw [neg_smul]
       refine lI (by rw [card_insert_of_notMem hj, card_insert_of_notMem ha]; omega)
        ((d2 rfl (by simp [hja, add_comm]) HEq.rfl hε).trans ?_)
       have ha' : a ∉ insert j T := fun s => (mem_insert.mp s).elim h.ne ha
       have ec : 1 + #(insert j T) = #(insert j (insert a T)) := by
        rw [card_insert_of_notMem hja, card_insert_of_notMem hj, card_insert_of_notMem ha]; omega
       rw [map_zsmul]; refine la ec ε ((kh A b _ a ha'
        fun y hy => (mem_insert.mp hy).elim (· ▸ h) (hm y)).symm.trans ?_); rw [insert_comm]
 let _ := i5 A.I₁; have := lx q.1.2; have : #q.1.1 + 2 * (q.1.2.sum fun _ a => a) = m := q.2
 have h0 : HEq (normShuf b 1 m (g j) (thetaCycle A b m q)) (normShuf b (1 + #q.1.1) _
   (normShuf b 1 #q.1.1 (g j) (ex q.1.1)) (cartierDivProdList A b q.1.2 _)) :=
  (d2 rfl (by omega) HEq.rfl (dn b _ _)).trans (gs _ _ _)
 by_cases hj : j ∈ q.1.1
 · rw [(hi q.1.1).1 hj, map_zero, LinearMap.zero_apply] at h0
   rw [show bQ b hb 1 m (bo b hb (A.sJ j)) (thetaClass A b hb m q) = 0 from
    (Quotient.mk_eq_zero _).mpr ⟨0, (map_zero _).trans
    (eq_of_heq (h0.trans (kH b (by omega)))).symm⟩]; exact zero_mem _
 · obtain ⟨ε, hε⟩ := (hi q.1.1).2 hj
   let q' : ExtPolyIdx A.J A.I₁ (1 + m) := ⟨(insert j q.1.1, q.1.2), by
    dsimp only; rw [card_insert_of_notMem hj]; omega⟩
   rw [show bQ b hb 1 m _ _ = (ε : F) • thetaClass A b hb (1 + m) q' by
    rw [Int.cast_smul_eq_zsmul]; exact congrArg mk (Subtype.ext (eq_of_heq
     ((h0.trans (d2 (by simp [hj, add_comm]) rfl hε HEq.rfl)).trans (by
      rw [map_zsmul, LinearMap.smul_apply]
      exact la (by rw [card_insert_of_notMem hj]; omega) ε (dn b _ _).symm))))]
   exact smul_mem _ _ (subset_span ⟨q', rfl⟩)
private lemma l1 (hb : b none = 1) (r : A.I₁) (d : ℕ) (hd : d ≠ 0) {m : ℕ}
  (q : ExtPolyIdx A.J A.I₁ m) :
  bQ b hb (2 * d) m (ae b (normDivPow b (cartierModCycle A b r) d)
   ((normDivPow_cycle b hb _).2 (lF A b hb 0 r).1 d)) (thetaClass A b hb m q) ∈
   span F (Set.range (thetaClass A b hb (2 * d + m))) := by
 classical
 let _ := i5 A.I₁; let cm := cartierModCycle A b; let dp := cartierDivProdList A b
 let μ := q.1.2; let μ' := μ + single r d; let N := (d + μ r).choose d
 have hR (L : List A.I₁) : r ∉ L -> (L.map μ).sum = (L.map μ').sum ∧ HEq (dp μ L) (dp μ' L) := by
  induction L with
  | nil => exact fun _ => ⟨rfl, HEq.rfl⟩
  | cons t T ih =>
   intro hn; obtain ⟨ht, hT⟩ := not_or.mp (mt List.mem_cons.mpr hn); obtain ⟨e, he⟩ := ih hT
   have hm : μ' t = μ t := by simp [μ', Ne.symm ht]
   exact ⟨by simp [hm, e], (dn b _ _).trans ((d2 (by rw [hm]) (by rw [e]) (by rw [hm]) he).trans
    (dn b _ _).symm)⟩
 have h0c (L : List A.I₁) (hp : L.Pairwise (· < ·)) (hL : ∀ s ∈ L, r < s) (h0 : r ∉ L -> μ r = 0) :
   ∃ L', d + (L.map μ).sum = (L'.map μ').sum ∧ L'.Pairwise (· < ·) ∧
    (∀ s, s ∈ L' ↔ s = r ∨ s ∈ L) ∧
    HEq (normShuf b (2 * d) _ (normDivPow b (cm r) d) (dp μ L)) (N • dp μ' L') := by
  have hn : r ∉ L := fun t => (hL r t).false; have hz := h0 hn
  have hm : μ' r = d := by simp [μ', hz]
  obtain ⟨e, he⟩ := hR L hn
  exact ⟨r :: L, show d + _ = μ' r + (L.map μ').sum by rw [hm, e], List.pairwise_cons.mpr ⟨hL, hp⟩,
   by simp, by simp only [N, hz, add_zero, Nat.choose_self, one_smul]
               exact (d2 (by rw [hm]) (by rw [e]) (by rw [hm]) he).trans (dn b _ _).symm⟩
 have hli (L : List A.I₁) : L.Pairwise (· < ·) -> (r ∉ L -> μ r = 0) ->
   ∃ L', d + (L.map μ).sum = (L'.map μ').sum ∧ L'.Pairwise (· < ·) ∧
    (∀ s, s ∈ L' ↔ s = r ∨ s ∈ L) ∧
    HEq (normShuf b (2 * d) _ (normDivPow b (cm r) d) (dp μ L)) (N • dp μ' L') := by
  induction L with
  | nil => exact fun hp => h0c [] hp (by simp)
  | cons s R ih =>
   intro hpw h0; obtain ⟨hsR, hpR⟩ := List.pairwise_cons.mp hpw
   rcases lt_trichotomy r s with h | rfl | h
   · exact h0c _ hpw (fun _ t => (List.mem_cons.mp t).elim (· ▸ h) fun u => h.trans (hsR _ u)) h0
   · obtain ⟨e, he⟩ := hR R fun t => (hsR r t).false; have hm : μ' r = d + μ r := by
      simp [μ', add_comm]
     refine ⟨r :: R, by simp [hm, ← e, add_assoc], hpw, by simp,
      (((d2 rfl (by simp [mul_add]) HEq.rfl (dn b _ _)).trans ((gs _ _ _).trans
       (d2 (by ring) (by rw [e]) (lV (cm r) d (μ r)) he))).trans ?_)⟩
     rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]; exact j6 (by simp [hm, mul_add]) N
      ((d2 (by rw [hm]) rfl (by rw [hm]) HEq.rfl).trans (dn b _ _).symm)
   · obtain ⟨R', e, hp', hm', he⟩ := ih hpR fun t => h0 fun u => (List.mem_cons.mp u).elim h.ne' t
     have hm : μ' s = μ s := by simp [μ', h.ne]
     refine ⟨s :: R', by simp [hm, ← e, add_left_comm], List.pairwise_cons.mpr
      ⟨fun t ht => ((hm' t).mp ht).elim (· ▸ h) (hsR t), hp'⟩, fun _ => by simp [hm', or_left_comm],
      (((d2 rfl (by simp [mul_add]) HEq.rfl (dn b _ _)).trans ((gs _ _ _).trans
       ((d2 (Nat.add_comm _ _) rfl (k6 d (2 * μ s) _ _) HEq.rfl).trans ((gs _ _ _).symm.trans
        (d2 (by rw [← hm]) (by omega) (by rw [← hm]) he))))).trans ?_)⟩
     rw [map_nsmul]; exact j6 (by simp [mul_add]) N (dn b _ _).symm
 let L := μ.support.sort (· ≤ ·)
 obtain ⟨L', e, hp', hm', hL'⟩ := hli L
  ((pairwise_sort μ.support (· ≤ ·)).imp₂ (fun _ _ => lt_of_le_of_ne) (sort_nodup _ _))
  fun h => notMem_support_iff.mp fun s => h ((mem_sort _).mpr s)
 rw [((List.perm_ext_iff_of_nodup hp'.nodup (sort_nodup _ _)).mpr fun s => (hm' s).trans (by
  simp only [L, mem_sort, mem_support_iff, μ', Finsupp.add_apply, single_apply]
  by_cases hs : s = r; · subst hs; simp [hd]
  · simp [hs, Ne.symm hs])).eq_of_pairwise (fun _ _ _ _ => le_antisymm) (hp'.imp le_of_lt)
  (pairwise_sort μ'.support (· ≤ ·))] at e hL'
 have : (L.map μ).sum = μ.sum fun _ a => a := lx μ
 have : #q.1.1 + 2 * (μ.sum fun _ a => a) = m := q.2
 let q' : ExtPolyIdx A.J A.I₁ (2 * d + m) := ⟨(q.1.1, μ'), by
  dsimp only; rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl]; omega⟩
 rw [show bQ b hb (2 * d) m _ _ = (N : F) • thetaClass A b hb (2 * d + m) q' by
  rw [Nat.cast_smul_eq_nsmul]; exact congrArg mk (Subtype.ext (eq_of_heq
   (((d2 rfl (by omega) HEq.rfl (dn b _ _)).trans ((gs _ _ _).trans
    ((d2 (Nat.add_comm _ _) rfl (k6 d #q.1.1 _ _) HEq.rfl).trans
     ((gs _ _ _).symm.trans (d2 rfl (by omega) HEq.rfl hL'))))).trans
    (by rw [map_nsmul]; exact j6 (by omega) N (dn b _ _).symm))))]
 exact smul_mem _ _ (subset_span ⟨q', rfl⟩)
end
/-- Spanning of `NormHH b n` by the adapted `p`-basis homology classes `thetaClass`. -/
lemma thetaClass_top_le_span {k F ι : Type u} [Field k] [Field F] [Algebra k F]
    {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
    [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
    (A : AdaptedPBasis k F p) [LinearOrder A.J]
    (b : Module.Basis (Option ι) k F) (hb : b none = 1) (n : ℕ) :
    (⊤ : Submodule F (NormHH b n)) ≤ Submodule.span F (Set.range (thetaClass A b hb n)) := by
 classical
 let M m := span F (Set.range (thetaClass A b hb m))
 let ac (d : ℕ) : Submodule F (NormHH b d) :=
  ⟨⟨⟨{x | ∀ m, ∀ y ∈ M m, bQ b hb d m x y ∈ M (d + m)}, fun ha hc m y hy => by
   simp [add_mem (ha m y hy) (hc m y hy)]⟩, fun _ _ _ => by simp [zero_mem]⟩,
   fun r _ ha m y hy => by simp [smul_mem _ r (ha m y hy)]⟩
 have hmk {m} {x y : NormChain b m} (hx hy) (e : x = y) : ae b x hx = ae b y hy :=
  congrArg mk (Subtype.ext e)
 have hz0 {m} {z : NormChain b m} (hz) (h : z ∈ LinearMap.range (normDiff b m)) :
   ae b z hz = 0 := (Quotient.mk_eq_zero _).mpr h
 have hsp {d x} (H : ∀ m q, bQ b hb d m x (thetaClass A b hb m q) ∈ M (d + m)) : x ∈ ac d :=
  fun m _ hy => span_induction (hx := hy) (fun _ ⟨q, hq⟩ => hq ▸ H m q) (by simp)
   (fun _ _ _ _ u v => by simp [add_mem u v]) fun r _ _ u => by simp [smul_mem _ r u]
 have hac {a c} {u : NormChain b a} {v : NormChain b c} (hu hv) (Hu : ae b u hu ∈ ac a)
   (Hv : ae b v hv ∈ ac c) :
   ae b (normShuf b a c u v) (ai b hb hu hv) ∈ ac (a + c) :=
  fun m y => induction_on _ y fun ⟨t, ht⟩ hy => by
   have hc := i6 M hb (add_assoc a c m).symm (Hu (c + m) _ (Hv m (mk ⟨t, ht⟩) hy))
   rwa [hmk _ (ai b hb (ai b hb hu hv) ht)
    (eq_of_heq ((dn b _ _).trans (gs u v t)))] at hc
 have ha0 {z : NormChain b 0} (hz) (he : z = single Fin.elim0 1) : ae b z hz ∈ ac 0 :=
  fun m y => induction_on _ y fun ⟨t, ht⟩ hy => by
   have hc := i6 M hb (zero_add m).symm hy
   rwa [hmk _ (ai b hb hz ht) (by rw [he, am])] at hc
 have hd1 (x : F) : bo b hb x ∈ ac 1 := by
  obtain ⟨T, c, hx⟩ := lX A b hb x; rw [hx]
  exact sum_mem fun j _ => smul_mem _ _ (hsp fun _ => lW A b hb j)
 have hd2 (w : NormChain b 2) (hw : w ∈ normCycles b 2) : ∀ d,
   ae b (normDivPow b w d) ((normDivPow_cycle b hb w).2 hw d) ∈ ac (2 * d) := by
  let dc {u} (hu : u ∈ normCycles b 2) (d) := (normDivPow_cycle b hb u).2 hu d
  have h00 (z : NormChain b 2) (hz) : ae b (normDivPow b z 0) hz ∈ ac (2 * 0) :=
   ha0 hz ((dt b z).trans (congrArg (single · 1) (funext fun i => i.elim0)))
  have had {u v} (hu : u ∈ normCycles b 2) (hv : v ∈ normCycles b 2)
    (Hu : ∀ d, ae b (normDivPow b u d) (dc hu d) ∈ ac (2 * d))
    (Hv : ∀ d, ae b (normDivPow b v d) (dc hv d) ∈ ac (2 * d)) (d) :
    ae b (normDivPow b (u + v) d) (dc (add_mem hu hv) d) ∈ ac (2 * d) := by
   let fs (s : Fin (d + 1)) : normCycles b (2 * d) := ⟨normChainCast b (by omega)
    (normShuf b _ _ (normDivPow b u s.1) (normDivPow b v (d - s.1))),
    an b hb _ (ai b hb (dc hu _) (dc hv _))⟩
   rw [show ae b (normDivPow b (u + v) d) _ = ∑ s, (normBoundaries b _).mkQ (fs s) from
    (congrArg (normBoundaries b _).mkQ (Subtype.ext ((bw b u v d).trans
     (AddSubmonoidClass.coe_finsetSum fs univ).symm))).trans (map_sum _ _ _)]
   refine sum_mem fun s _ m y => induction_on _ y fun ⟨t, ht⟩ hy => ?_
   have hc := i6 M hb (congrArg (· + m) (by omega : 2 * s.1 + 2 * (d - s.1) = 2 * d))
    (hac _ _ (Hu s.1) (Hv (d - s.1)) m (mk ⟨t, ht⟩) hy)
   rwa [hmk _ (ai b hb (fs s).2 ht) (by dsimp only [fs]; rw [li b])] at hc
  have hsm {α : Type u} (U : Finset α) (g : α -> NormChain b 2) (hg : ∀ a, g a ∈ normCycles b 2)
    (H : ∀ a d, ae b (normDivPow b (g a) d) (dc (hg a) d) ∈ ac (2 * d)) :
    ∀ d, ae b (normDivPow b (∑ a ∈ U, g a) d) (dc (sum_mem fun a _ => hg a) d) ∈ ac _ :=
   Finset.induction_on U (fun d => by
    rw [hmk _ (dc (normCycles b 2).zero_mem d) (congrArg (normDivPow b · d) sum_empty)]
    cases d with
    | zero => exact h00 0 _
    | succ d =>
     rw [hz0 _ ⟨0, (map_zero _).trans (aJ b d).symm⟩]; exact zero_mem _)
    fun a T ha ih d => by
     rw [hmk _ (dc (add_mem (hg a) (sum_mem fun y _ => hg y)) d)
      (congrArg (normDivPow b · d) (sum_insert ha))]
     exact had (hg a) (sum_mem fun y _ => hg y) (H a) ih d
  let gc : A.I₁ ⊕ {t : A.J × A.J // t.1 < t.2} -> NormChain b 2 :=
   Sum.elim (cartierModCycle A b) fun t => normExtChain b 2 ![A.sJ t.1.1, A.sJ t.1.2]
  have hgc (i) : gc i ∈ normCycles b 2 :=
   Sum.casesOn i (fun r => (lF A b hb 0 r).1) fun _ => av b hb _
  obtain ⟨cf, hcf⟩ := mem_span_range_iff_exists_finsupp.mp
   (show ae b w hw ∈ span F (Set.range fun i => ae b (gc i) (hgc i)) by
    by_contra hn; obtain ⟨ψ, hψ, hne⟩ := lw _ hn; let eD := barHHEquivDualNormHH b hb 2
    obtain ⟨f, hfn, hfc⟩ := ba b hb 2 (eD.symm ψ)
    have h1 := eD.apply_symm_apply ψ; rw [← hfc] at h1
    have hp (i) : normPair b 2 f.1 (gc i) = 0 := (iP b hb f.2 hfn ⟨_, _⟩).symm.trans
     ((LinearMap.congr_fun h1 _).trans (hψ _ (subset_span ⟨i, rfl⟩)))
    exact hne ((eD.apply_symm_apply ψ).symm.trans (by
     rw [← hfc, show (j1 f : BarHH k F 2) = 0 from (Quotient.mk_eq_zero _).mpr (l3 A b hb f hfn
      (fun i j h => hp (.inr ⟨(i, j), h⟩)) fun r => hp (.inl r)), map_zero])))
  have hsu := sum_mem fun i (_ : i ∈ cf.support) => smul_mem (normCycles b 2) (cf i) (hgc i)
  obtain ⟨η, hη⟩ : w - ∑ i ∈ cf.support, cf i • gc i ∈ LinearMap.range (normDiff b 2) :=
   (Quotient.mk_eq_zero (normBoundaries b 2)).mp (by
    change (normBoundaries b 2).mkQ (⟨w, hw⟩ - ⟨_, hsu⟩) = 0; rw [Finsupp.sum] at hcf
    rw [map_sub, show (⟨_, hsu⟩ : normCycles b 2) = ∑ i ∈ cf.support, cf i • ⟨gc i, hgc i⟩ from
     Subtype.ext (AddSubmonoidClass.coe_finsetSum (fun i => cf i • (⟨gc i, hgc i⟩ : normCycles b 2))
      cf.support).symm, map_sum]
    exact sub_eq_zero.mpr ((sum_congr rfl fun _ _ => map_smul _ _ _).trans hcf).symm)
  have hbd := aU b hb 2 ⟨η, rfl⟩
  intro d; rw [hmk _ (dc (add_mem hsu hbd) d) (congrArg (normDivPow b · d) (eq_add_of_sub_eq'
   hη.symm))]
  refine had hsu hbd (hsm cf.support _ (fun i => smul_mem _ _ (hgc i)) fun i => fun
   | 0 => h00 _ _
   | d + 1 => by
    rw [hmk _ (smul_mem _ (cf i ^ (d + 1)) (dc (hgc i) _)) (bO b _ _ _),
     show ae b (_ • _) _ = cf i ^ (d + 1) • ae b _ (dc (hgc i) _) from
      map_smul (normBoundaries b _).mkQ (cf i ^ (d + 1)) ⟨_, dc (hgc i) _⟩]
    refine (ac _).smul_mem _ ?_; rcases i with r | t
    · exact hsp fun _ => l1 A b hb r (d + 1) d.succ_ne_zero
    · rcases d with _ | d
      · have hc1 (u) : normChainGen b 1 1 ![u] ∈ normCycles b 1 :=
         LinearMap.congr_fun (be b hb) _
        have heq : normDivPow b (gc (.inr t)) 1 =
          normShuf b 1 1 (normChainGen b 1 1 ![A.sJ t.1.1]) (normChainGen b 1 1 ![A.sJ t.1.2]) :=
         (ck b _).trans (by
          dsimp only [gc, Sum.elim_inr, normExtChain]
          rw [aa, aa, ay]
          exact congrArg (normShuf b 1 1 _) (congrArg (normChainGen b 1 1)
           (funext fun s => by rw [Subsingleton.elim s 0]; rfl)))
        rw [hmk _ (ai b hb (hc1 _) (hc1 _)) heq]
        exact hac (hc1 _) (hc1 _) (hd1 (A.sJ t.1.1)) (hd1 (A.sJ t.1.2))
      · rw [hz0 (dc (hgc (.inr t)) (d + 2)) (bY b hb
         (A.sJ t.1.1) (A.sJ t.1.2) (Nat.le_add_left 2 d))]; exact zero_mem _)
   (fun d => match d with
    | 0 => h00 _ _
    | d + 1 => by
     rw [hz0 _ (bS b hb η d.succ_pos)]; exact zero_mem _) d
 rintro q -; refine induction_on _ q fun ⟨z, hz⟩ => ?_
 obtain ⟨E, S, _, bE, hE, zE, hS, hzE, hdf⟩ := b5 b hb n z hz
 have _ : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
 let _ := ZMod.algebra E p; have _ := cn p k E; have _ := fh p k E
 obtain ⟨AE⟩ := exists_adaptedPBasis k E p; let _ := i5 AE.J
 obtain ⟨_, _, h3⟩ := cJ (p := p) #S k E S rfl hS
 obtain ⟨hJ, hI, hfd, hfr⟩ := h3 AE n; let _ := hJ; let _ := hI; let _ := hfd
 have _ := bU AE.J AE.I₁ n; let _ := Fintype.ofFinite (ExtPolyIdx AE.J AE.I₁ n)
 have _ := co (barHHEquivDualNormHH bE hE n).finiteDimensional
 have hfn : Fintype.card (ExtPolyIdx AE.J AE.I₁ n) = Module.finrank E (NormHH bE n) := by
  rw [← Subspace.dual_finrank_eq, ← (barHHEquivDualNormHH bE hE n).finrank_eq, hfr,
   Nat.card_eq_fintype_card]
 obtain ⟨g, hgm, hgs⟩ := lh E.val hE hb n
 have hze : (mk ⟨z, hz⟩ : NormHH b n) = g (ae bE zE hzE) :=
  (eq_of_sub_eq_zero ((Quotient.mk_eq_zero (normBoundaries b n)).mpr hdf)).symm.trans
   (hgm zE hzE).symm
 by_cases he : IsEmpty (ExtPolyIdx AE.J AE.I₁ n)
 · have _ := Module.finrank_zero_iff.mp (hfn.symm.trans Fintype.card_eq_zero)
   rw [hze, Subsingleton.elim (ae bE zE hzE) 0, map_zero]; exact zero_mem _
 have _ := not_isEmpty_iff.mp he
 let BE := basisOfLinearIndependentOfCardEqFinrank (thetaClass_linearIndependent AE bE hE n) hfn
 rw [hze, ← BE.sum_repr (ae bE zE hzE), map_sum]; refine sum_mem fun qE _ => ?_
 rw [hgs, show BE qE = thetaClass AE bE hE n qE by simp [BE]]; refine smul_mem _ _ ?_
 dsimp only [thetaClass]; rw [hgm]; rcases qE with ⟨⟨SE, μE⟩, hqE⟩
 have hex (m : ℕ) : ∀ v : Fin m -> F,
   ae b (normExtChain b m v) (av b hb v) ∈ ac m := by
  induction m with
  | zero => exact fun _ => ha0 mem_top rfl
  | succ m ih =>
   intro v k' y; refine induction_on _ y fun ⟨t, ht⟩ hy => ?_
   have hc := i6 M hb (congrArg (· + k') (Nat.add_comm 1 m))
    (hac (LinearMap.congr_fun (be b hb) _) (av b hb _)
     (hd1 (v 0)) (ih (tailTuple v)) k' (mk ⟨t, ht⟩) hy)
   rwa [hmk _ (ai b hb (av b hb v) ht)
    (by dsimp only [normExtChain]; rw [li b])] at hc
 have hlm (L : List AE.I₁) : ae b (ab E.val bE b _ (cartierDivProdList AE bE μE L))
   (j4 E.val hE hb (lm AE bE hE μE L)) ∈ M (2 * (L.map μE).sum) := by
  induction L with
  | nil => exact (hmk _ mem_top (ar E.val bE b)).symm ▸
    subset_span ⟨⟨(∅, 0), by simp⟩, hmk _ _ (lU A b ∅ _)⟩
  | cons r rs ih =>
   exact (hmk _ _ ((aG E.val bE b (Nat.mul_add 2 (μE r) (rs.map μE).sum).symm _).trans
    (congrArg _ ((a8 E.val bE b _ _ _ _).trans
     (congrArg (normShuf b _ _ · _) (cd E.val bE hE b hb _ _)))))).symm ▸
    i6 M hb (Nat.mul_add 2 _ _).symm (hd2 _ (j4 E.val hE hb (lF AE bE hE 0 r).1) (μE r) _ _ ih)
 change ae b (ab E.val bE b n (thetaCycle AE bE n ⟨(SE, μE), hqE⟩)) _ ∈ M n
 dsimp only [thetaCycle]; simp_rw [aG, a8,
  lL E.val hE hb #SE fun t => AE.sJ (SE.orderEmbOfFin rfl t)]
 exact i6 M hb _ (hex _ _ _ _ (hlm _))
end
/-- Positive-characteristic Hochschild homology `F`-basis indexed by `ExtPolyIdx A.J A.I_1 n`. -/
noncomputable def hochschildHomology_general_charP {k F ι : Type u} [Field k] [Field F]
  [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
  [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
  (A : AdaptedPBasis k F p) [LinearOrder A.J]
  (b : Module.Basis (Option ι) k F) (hb : b none = 1) (n : ℕ) :
  Module.Basis (ExtPolyIdx A.J A.I₁ n) F (NormHH b n) :=
 Module.Basis.mk (thetaClass_linearIndependent A b hb n) (thetaClass_top_le_span A b hb n)
/-- Basis evaluation for `hochschildHomology_general_charP`. -/
lemma hochschildHomology_general_charP_apply {k F ι : Type u} [Field k] [Field F] [Algebra k F]
  {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
  [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
  (A : AdaptedPBasis k F p) [LinearOrder A.J]
  (b : Module.Basis (Option ι) k F) (hb : b none = 1) (n : ℕ) (q : ExtPolyIdx A.J A.I₁ n) :
  hochschildHomology_general_charP A b hb n q = thetaClass A b hb n q :=
 Module.Basis.mk_apply _ _ q
section
open Finset Submodule Submodule.Quotient Finsupp
/-- All-characteristic HKR bijectivity of `barHHToAltForm k F n` for Mac Lane separable `k <= F`. -/
theorem barHHToAltForm_bijective {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hsep : IsMacLaneSeparable k F) (n : ℕ) : Function.Bijective (barHHToAltForm k F n) := by
 refine ⟨fun c₁ c₂ he => sub_eq_zero.mp ?_, a6 k F n⟩
 obtain ⟨_, b, hb⟩ := exists_normBasis k F
 obtain ⟨f, hfn, hfc⟩ := ba b hb n (c₁ - c₂)
 have he0 (v : Fin n -> F) : normPair b n f.1 (normExtChain b n v) = 0 := by
  rw [au b hb hfn, ← aE, show jw f =
   barHHToAltForm k F n (c₁ - c₂) by rw [← hfc]; rfl, map_sub, he, sub_self]; rfl
 refine (barHHEquivDualNormHH b hb n).injective ((LinearMap.ext fun qz => ?_).trans
  (map_zero _).symm)
 rcases CharP.exists k with ⟨p, _⟩; rcases CharP.char_is_prime_or_zero k p with hp | rfl
 · have _ : Fact p.Prime := ⟨hp⟩
   have _ : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
   let _ := ZMod.algebra k p; let _ := ZMod.algebra F p; have _ := cn p k F
   obtain ⟨A⟩ := exists_adaptedPBasis k F p
   have _ := bv hsep A
   let _ := i5 A.J; let B := hochschildHomology_general_charP A b hb n
   rw [← B.linearCombination_repr qz, linearCombination_apply, Finsupp.sum, map_sum]
   refine sum_eq_zero fun ⟨⟨S, μ⟩, hq⟩ _ => ?_
   cases (Finsupp.ext fun r => (IsEmpty.false r).elim : μ = 0); obtain rfl : #S = n := by
    simpa using hq
   rw [map_smul, hochschildHomology_general_charP_apply, ← hfc, show barHHEquivDualNormHH b hb #S
    (j1 f) (thetaClass A b hb #S ⟨(S, 0), hq⟩) = 0 from (iP b hb f.2 hfn ⟨_, thetaCycle_mem_cycles
     A b hb #S _⟩).trans ((congrArg _ (lU A b S hq)).trans (he0 _)), smul_zero]
 · have _ := CharP.charP_to_charZero k
   exact span_induction (p := fun y _ => barHHEquivDualNormHH b hb n (c₁ - c₂) y = 0)
    (hx := l2 b hb n mem_top) (fun _ h => by
     rcases h with ⟨v, rfl⟩; rw [← hfc]; exact (iP b hb f.2 hfn ⟨_, _⟩).trans
      (he0 v)) (map_zero _)
    (fun _ _ _ _ u v => by rw [map_add, u, v, add_zero])
    fun _ _ _ u => by rw [map_smul, u, smul_zero]
end
/-- Degree-`n` all-characteristic HKR isomorphism `HH k F n <->_l[F] AltForm F (Omega_{F/k}) n`. -/
noncomputable def hhEquivAltForm {k F : Type u} [Field k] [Field F] [Algebra k F]
  (hsep : IsMacLaneSeparable k F) (n : ℕ) : HH k F n ≃ₗ[F] AltForm F (Ω[F ⁄ k]) n :=
 (yonedaLinearEquivBarHH k F n).trans
  (LinearEquiv.ofBijective (barHHToAltForm k F n) (barHHToAltForm_bijective hsep n))
/-- Degree-`n` HKR isomorphism `HH k F n <->_l[F] AltMultiderivation k F n`. -/
noncomputable def hhEquivAltMultideriv {k F : Type u} [Field k] [Field F] [Algebra k F]
  (hsep : IsMacLaneSeparable k F) (n : ℕ) : HH k F n ≃ₗ[F] AltMultiderivation k F n :=
 let he {a c : AltMultiderivation k F n} (h : a.1 = c.1) : a = c :=
  (altMultiderivEquiv k F n).injective (Subtype.ext h)
 (hhEquivAltForm hsep n).trans (LinearEquiv.ofBijective
  ⟨⟨altFormKaehlerToMultideriv k F n, fun _ _ => he (AlternatingMap.ext fun _ => rfl)⟩,
   fun _ _ => he (AlternatingMap.ext fun _ => rfl)⟩
  (altFormKaehlerToMultideriv_bijective k F n))
/-- Bijectivity of `hhToAltAlg k F` for Mac Lane separable field extensions. -/
lemma hhToAltAlg_bijective (k F : Type u) [Field k] [Field F] [Algebra k F]
    (hsep : IsMacLaneSeparable k F) : Function.Bijective (hhToAltAlg k F) :=
  let e n := LinearEquiv.ofBijective (barHHToAltForm k F n) (barHHToAltForm_bijective hsep n)
  let f : (⨁ n, BarHH k F n) →ₗ[F] ⨁ n, AltForm F (Ω[F ⁄ k]) n :=
    DirectSum.lmap fun n => (e n).toLinearMap
  let g : (⨁ n, AltForm F (Ω[F ⁄ k]) n) →ₗ[F] ⨁ n, BarHH k F n :=
    DirectSum.lmap fun n => (e n).symm.toLinearMap
  (show Function.Bijective f from ⟨fun x y h =>
    let hl : g.comp f = .id := DirectSum.linearMap_ext F fun _ => LinearMap.ext fun _ => by
      simp [f, g]
    (LinearMap.congr_fun hl x).symm.trans ((congrArg g h).trans (LinearMap.congr_fun hl y)),
   fun y => ⟨g y, LinearMap.congr_fun (show f.comp g = .id from
    DirectSum.linearMap_ext F fun _ => LinearMap.ext fun _ => by simp [f, g]) y⟩⟩).comp
   (yonedaAlgebraEquivBarCohomology k F).bijective
/-- All-characteristic HKR graded `F`-algebra isomorphism
`(Sum_n HH k F n) <->_a[F] AltAlgebra F (Omega_{F/k})` for Mac Lane separable field extensions. -/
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
private abbrev NC := @NormChain k F i _ _ _
private abbrev IN := IsNormCochain k F
private abbrev ZB := barCocycles k F
private abbrev sE := @Subsingleton.elim
private noncomputable abbrev sB := @finsuppSubFinset
private noncomputable abbrev cW := @cliffordWeight
private abbrev cF := @AddSubmonoidClass.coe_finsetSum
private abbrev nM := @Finsupp.notMem_support_iff
private abbrev mS := @Finset.mul_sum
private abbrev fM := @Finset.sum_mul
private abbrev fS := @Finset.smul_sum
private abbrev uM := @support_mono
private abbrev uC := @MulMemClass.coe_mul
private abbrev lS := @linearCombination_single
private abbrev sA := @LinearMap.smul_apply
private abbrev mC := @mem_center_iff
private abbrev sR := @sum_range_succ'
private abbrev sP := @Finset.prod_congr
private abbrev sG := @Finset.sum_congr
private abbrev mA := @mul_assoc
private abbrev jC := @DFunLike.congr_fun
private abbrev cA := @LinearMap.comp_apply
private abbrev mT := @prod_map_toList
private abbrev mZ := @map_zsmul
private abbrev bA := @ci
private abbrev aA := @LinearMap.add_apply
private abbrev mB {a : Type u} [DecidableEq a] {u v : a →₀ ℕ} := b8 u v
private noncomputable abbrev ZN := normCycles b
private noncomputable abbrev lC {a V : Type u} [AddCommGroup V] [Module F V] :=
 linearCombination (α := a) (M := V) F
private noncomputable abbrev nC {m n} := normChainCast b (m := m) (n := n)
private noncomputable abbrev nS := normShuf b
private noncomputable abbrev nP := normPair b
private noncomputable abbrev c1 := normCons b
private noncomputable abbrev dW := normDivPow b
private noncomputable abbrev u0 (b : Module.Basis (Option i) k F) : NC b 0 := single Fin.elim0 1
private noncomputable abbrev g1 (b : Module.Basis (Option i) k F) (x : F) : NC b 1 :=
 normChainGen b 1 1 ![x]
private noncomputable abbrev lP {R : Type u} [Semiring R] (x : R) : Polynomial R := 1 + .C x * .X
private lemma cR {n} (z : NC b n) : normChainCast b rfl z = z := aa b z
private abbrev zL := am b
private abbrev nK := a7 b
private abbrev hC := cB b
private noncomputable abbrev jO := normExtChain b
private abbrev zR := ay b
private abbrev pS {n} := ak b (n := n)
private lemma sI {a : Type u} {m : (a →₀ F) -> Prop} (z : m 0) (u : ∀ x y, m x -> m y -> m (x + y))
 (s : ∀ (c : F) x, m x -> m (c • x)) (o : ∀ x, m (single x 1)) (x) : m x := by
 classical exact induction_linear x z u fun x c => smul_single_one x c ▸ s c _ (o x)
private lemma lE {a V : Type u} [AddCommGroup V] [Module F V] {f g : (a →₀ F) →ₗ[F] V}
 (h : ∀ x, f (single x 1) = g (single x 1)) (x) : f x = g x := by
 classical exact jC (lhom_ext' fun x => LinearMap.ext_ring (h x)) x
private abbrev pG := @aH k F i _ _ _ b
private abbrev nR := @ba k F i _ _ _ b
private lemma p0 {n} (z : NC b n) : nP n 0 z = 0 := lE (g := 0) (fun _ => by simp [pS]) z
private lemma fI {J : Type u} [LinearOrder J] {m : Finset J -> Prop} (e : m ∅)
 (s : ∀ j S, (∀ x ∈ S, j < x) -> m S -> m (insert j S)) (T) : m T := by
 induction T using strongInduction with | H T ih =>
 exact T.eq_empty_or_nonempty.elim (·.symm ▸ e) fun n => let x := T.min'_mem n; insert_erase x ▸
  s _ _ (fun _ h => (T.min'_le _ (mem_of_mem_erase h)).lt_of_ne (ne_of_mem_erase h).symm)
   (ih _ (erase_ssubset x))
private lemma p2 {a R : Type u} [DecidableEq a] [CommSemiring R] (S : Finset a) (f g : a -> R)
 (h : ∀ x y, g x * g y = 0) : ∏ x ∈ S, (f x + g x) =
 ∏ x ∈ S, f x + ∑ x ∈ S, g x * ∏ y ∈ S.erase x, f y := by
 induction S using Finset.induction_on with | empty => simp | insert x S m ih =>
 rw [prod_insert m, prod_insert m, sum_insert m, erase_insert m, ih, mul_add, add_mul, add_mul, mS,
  mS, sum_eq_zero fun _ _ => show g x * _ = 0 by rw [<- mA, h, zero_mul], add_zero,
  <- add_assoc]; congr 1; exact sG rfl fun y q => by
  rw [erase_insert_of_ne fun e : x = y => m (e.symm ▸ q), prod_insert (mt mem_of_mem_erase m),
  mul_left_comm]
private lemma fP {a R : Type u} [CommSemiring R] {K : Finset a} {u : a →₀ ℕ} (h : u.support ⊆ K)
 (w : a -> ℕ -> R) : ∏ r ∈ K, ∑ j ∈ range (u r + 1), w r j = ∑ v ∈ sB u, ∏ r ∈ K, w r (v r) := by
 classical
 rw [prod_sum]; refine sum_bij' (fun t _ => indicator K t) (fun v _ r _ => v r)
  (fun _ x => mB.mpr fun r => if m : r ∈ K then by
   simpa [indicator_of_mem m] using Nat.le_of_lt_succ (mem_range.mp (mem_pi.mp x r m))
   else by simp [indicator_of_notMem m])
  (fun _ x => mem_pi.mpr fun r _ => mem_range_succ_iff.mpr (mB.mp x r))
  (fun _ _ => funext fun _ => funext fun m => indicator_of_mem m _)
  (fun _ x => Finsupp.ext fun r => if m : r ∈ K then indicator_of_mem m _ else by
   have := mB.mp x r; have := mt (@h r) m; simp_all) fun _ _ =>
  (sP rfl fun x _ => congrArg (w x.1) (indicator_of_mem x.2 _).symm).trans
   (prod_attach K _)
private lemma cG {Q J I : Type u} [CommRing Q] [Algebra F Q] [DecidableEq J] [DecidableEq I]
 (M : I -> J →₀ F) (u : J -> Q) (hu : ∀ j, u j * u j = 0) (W : Finset J) {K : Finset I} {t : I →₀ ℕ}
 (h : t.support ⊆ K) : ∏ r ∈ K, (∏ j ∈ W, lP (M r j • u j)).coeff (t r) =
 ∑ B ∈ W.powerset, cW M B t • ∏ j ∈ B, u j := open Polynomial in by
 have Z {S : Finset J} {K} {t : I →₀ ℕ} (h : t.support ⊆ K) : ∏ r ∈ t.support,
  (∏ j ∈ S, lP (M r j • u j)).coeff (t r) = ∏ r ∈ K, _ := prod_subset h fun _ _ n => by
   simp [nM.mp n, coeff_zero_eq_eval_zero, eval_prod, lP]
 have O {t : I →₀ ℕ} {r} (m : r ∈ t.support) : 0 < t r := Nat.pos_of_ne_zero (mem_support_iff.mp m)
 induction W using Finset.induction_on generalizing K t with
 | empty =>
  rw [<- Z h, powerset_empty, sum_singleton, cW, b6]; split_ifs with e; · simp [e]
  obtain ⟨_, m⟩ := support_nonempty_iff.mpr e
  simpa using prod_eq_zero m (by rw [coeff_one, if_neg (O m).ne'])
 | insert j W hj ih =>
  set R := t.support; let P r := ∏ x ∈ W, lP (M r x • u x)
  rw [<- Z h, sP rfl fun r m => show _ = (P r).coeff (t r) + M r j • u j * (P r).coeff (t r - 1) by
    rw [prod_insert hj, <- Nat.sub_add_cancel (O m)]
    simp [P, lP, add_mul, mA, X_mul, coeff_mul_X], p2 R _ _ fun _ _ => by
    rw [mul_mul_mul_comm, smul_mul_smul, hu, smul_zero, zero_mul], ih Subset.rfl,
   sum_powerset_insert hj]; refine congrArg (_ + ·) ((sG rfl fun r m => by
   rw [mA, <- show ∏ y ∈ R, (P y).coeff ((t - single r (1 : ℕ)) y) =
     (P r).coeff (t r - 1) * ∏ y ∈ R.erase r, (P y).coeff (t y) by
     rw [<- Finset.mul_prod_erase R _ m, tsub_apply, single_eq_same]; exact congrArg (_ * ·)
      (sP rfl fun _ q => by simp [single_eq_of_ne (ne_of_mem_erase q)]),
    ih (uM tsub_le_self), mS]).trans <| sum_comm.trans <| sG rfl fun B q => ?_)
  have N : j ∉ B := fun m => hj (mem_powerset.mp q m)
  simp_rw [smul_mul_smul, <- prod_insert N]
  rw [<- Finset.sum_smul, <- singleton_union, cW, <- c4 M
   (disjoint_singleton_left.mpr N), <- sum_subset (image_subset_iff.mpr fun r m => mB.mpr
    (single_le_iff.mpr (O m) : single r 1 ≤ t)) fun s l n => mul_eq_zero_of_left (of_not_not
     fun w => let ⟨r, e⟩ := (sum_eq_one_iff s).mp (by simpa using (bZ w).symm)
    n <| mem_image.mpr ⟨r, mem_support_iff.mpr <| Nat.one_le_iff_ne_zero.mp (by
     simpa [e] using mB.mp l r), e.symm⟩) _, sum_image (single_left_injective one_ne_zero).injOn]
  exact congrArg (· • _) (sG rfl fun r _ => by
   simp [cliffordWeight, Fintype.piFinset_singleton, filter_true_of_mem])
private def KC (_ : Module.Basis (Option i) k F) := ((Σ r, Fin r -> i) × Σ r, Fin r -> i) →₀ F
private noncomputable instance : AddCommGroup (KC b) := inferInstanceAs (AddCommGroup (_ →₀ F))
private noncomputable instance : Module F (KC b) := inferInstanceAs (Module F (_ →₀ F))
private lemma kL {a V : Type u} [AddCommGroup V] [Module F V] (f : a -> V) (p) :
 lC f (single p (1 : F)) = f p := by classical exact (lS ..).trans (one_smul ..)
private noncomputable def H {r s} : NC b r →ₗ[F] NC b s →ₗ[F] KC b :=
 lC fun u => lC fun v => single (⟨r, u⟩, ⟨s, v⟩) 1
private lemma oL {r n s} (p : r = n) x (y : NC b s) : H (nC p x) y = H x y := by cases p; rw [cR]
private lemma oR {r s n} (q : s = n) (x : NC b r) y : H x (nC q y) = H x y := by cases q; rw [cR]
private lemma kS (p) : (single p 1 : KC b) = H (b := b) (single p.1.2 1) (single p.2.2 1) := by
 unfold H; rw [kL]; exact (kL (fun v => (single (p.1, ⟨_, v⟩) 1 : KC b)) p.2.2).symm
private lemma kE {V : Type u} [AddCommGroup V] [Module F V] {f g : KC b →ₗ[F] V}
 (h : ∀ p, f (show KC b from single p 1) = g (show KC b from single p 1)) (x) : f x = g x := lE h x
private lemma o2 {r s} {V : Type u} [AddCommGroup V] [Module F V] (f : KC b →ₗ[F] V)
 (g : NC b r →ₗ[F] NC b s →ₗ[F] V) (h : ∀ u v, f (single (⟨r, u⟩, ⟨s, v⟩) 1) =
 g (single u 1) (single v 1)) (x y) : f (H x y) = g x y := lE (f := f ∘ₗ H.flip y)
 (g := g.flip y) (fun u => lE (f := f ∘ₗ H _) (g := g _) (fun v => by
  simpa [kS (b := b) (⟨r, u⟩, ⟨s, v⟩)] using h u v) y) x
private noncomputable def X : KC b →ₗ[F] KC b →ₗ[F] KC b := lC fun p => lC fun q => (-1 : ℤ) ^
 (p.2.1 * q.1.1) • H (nS _ _ (single p.1.2 1) (single q.1.2 1))
  (nS _ _ (single p.2.2 1) (single q.2.2 1))
private lemma kM {a c d e} (x : NC b a) (y : NC b c) (u : NC b d) (v : NC b e) :
 X (H x y) (H u v) = (-1 : ℤ) ^ (c * d) • H (nS a d x u) (nS c e y v) := by classical
 induction x using sI <;> [simp; simp_all; simp_all [smul_comm (_ : ℤ)]; induction y using sI <;>
  [simp; simp_all; simp_all [smul_comm (_ : ℤ)]; induction u using sI <;> [simp; simp_all;
   simp_all [smul_comm (_ : ℤ)]; induction v using sI <;> [simp; simp_all;
    simp_all [smul_comm (_ : ℤ)]; (rw [<- kS (b := b) (⟨_, _⟩, ⟨_, _⟩),
     <- kS (b := b) (⟨_, _⟩, ⟨_, _⟩)]; exact (jC (kL _ _) _).trans (kL _ _))]]]]
private noncomputable instance : Ring (KC b) := { (inferInstance : AddCommGroup (KC b)) with
 one := H (u0 b) (u0 b), mul x y := X x y, mul_zero _ := map_zero _, left_distrib _ := map_add _
 zero_mul := jC (map_zero X), right_distrib a c := jC (map_add _ a c)
 one_mul := kE (f := X (H (u0 b) (u0 b))) (g := .id) fun p => by simp [kS (b := b) p, kM, zL, oL,
  oR]
 mul_one := kE (f := X.flip (H (u0 b) (u0 b))) (g := .id) fun p => by simp [kS (b := b) p, kM, zR]
 mul_assoc x y z := kE (f := X.flip z ∘ₗ X.flip y) (g := X.flip (X y z)) (fun p =>
  let P : KC b := single p 1; kE (f := X.flip z ∘ₗ X P) (g := X P ∘ₗ X.flip z) (fun q =>
   let Q : KC b := single q 1; kE (f := X (X P Q)) (g := X P ∘ₗ X Q) (fun r => by
    dsimp only [P, Q]; rw [kS (b := b) p, kS (b := b) q, kS (b := b) r]
    simp only [cA, kM, mZ, sA, <- mul_zsmul, <- pow_add]
    rw [<- oL (add_assoc ..), <- oR (add_assoc ..), normShuf_assoc, normShuf_assoc]
    congr 2; ring) z) y) x }
private noncomputable instance : Algebra F (KC b) :=
 .ofModule (fun _ _ => jC (map_smul X ..)) fun c x => map_smul (X x) c
private noncomputable def Y (d : Bool) {r} : NC b r →ₗ[F] KC b := if d then H (u0 b) else
 H.flip (u0 b)
private lemma sC (d) {m n} (h : m = n) (z : NC b m) : Y d (nC h z) = Y d z := by cases h; rw [cR]
private lemma sM (d) {r s} (x : NC b r) (y : NC b s) : Y d x * Y d y = Y d (nS r s x y) := by
 cases d <;> exact (kM ..).trans (by simp [Y, zR])
private lemma sL {r s} (x : NC b r) (y : NC b s) : Y false x * Y true y = H x y :=
 (kM ..).trans (by simp [zL, zR, oR])
private lemma sF {s} (x : NC b 1) (y : NC b s) : Y true x * Y false y = (-1 : ℤ) ^ s • H y x :=
 (kM ..).trans (by simp [zL, zR, oL])
private lemma eP {a d} (h : a % 2 = d % 2) : (-1 : ℤ) ^ a = (-1 : ℤ) ^ d := by
 rw [neg_one_pow_eq_pow_mod_two, h, <- neg_one_pow_eq_pow_mod_two]
private lemma oE {r s} (x : NC b r) (y : NC b s) (h : Even (r + s)) : H x y ∈ center F (KC b) :=
 mC.mpr <| kE (f := X.flip (H x y)) (g := X (H x y)) fun p => by
  rw [LinearMap.flip_apply, kS (b := b) p, kM, kM, <- oL (add_comm ..), <- oR (add_comm ..)]
  simp only [normShuf_comm, mZ, sA, <- mul_zsmul, <- pow_add]
  exact congrArg (· • _) (eP <| by rcases h with ⟨w, h⟩; rw [mul_comm s, <- add_assoc, <- mul_add,
   h, <- two_mul, <- mul_assoc, mul_comm _ 2, mul_assoc, Nat.mul_add_mod_self_left, Nat.mul_mod,
   show r % 2 = s % 2 by omega, <- Nat.mul_mod])
private lemma k5 (d) {j} (x : NC b (2 * j)) : Y d x ∈ center F (KC b) := by
 cases d <;> exact oE _ _ ⟨j, by omega⟩
private noncomputable def W {n} : NC b n →ₗ[F] KC b := lC fun u => ∑ j : Fin (n + 1),
 H (single (fun t : Fin j => u ⟨t, by omega⟩) 1)
  (single (fun t : Fin (n - j) => u ⟨j + t, by omega⟩) 1)
private lemma a0 : W (u0 b) = 1 := by classical simp [W, lC, u0, sE _ Fin.elim0]; rfl
private lemma aC {m n} (h : m = n) (z : NC b m) : W (nC h z) = W z := by cases h; rw [cR]
private noncomputable def mL (a : i) : KC b →ₗ[F] KC b :=
 lC fun p => H (c1 p.1.1 a (single p.1.2 1)) (single p.2.2 1)
private lemma mO a {r s} (x : NC b r) (y : NC b s) : mL a (H x y) = H (c1 r a x) y :=
 o2 (mL a) (H ∘ₗ c1 r a) (fun _ _ => kL _ _) x y
private lemma aS {n} a (z : NC b n) : W (c1 n a z) = Y true (c1 n a z) + mL a (W z) :=
 lE (f := W ∘ₗ c1 n a) (g := H (u0 b) ∘ₗ c1 n a + mL a ∘ₗ W) (fun u : Fin n -> i => by classical
  simp only [cA, aA, nK, W, lC, lS, one_smul]
  rw [Fin.sum_univ_succ]; refine congrArg₂ _ (by simp [u0, sE _ Fin.elim0]; rfl)
   ((map_sum ..).trans <| sG rfl fun j _ => (mO a ..).trans ?_).symm
  dsimp only [Fin.val_succ]; rw [nK _ _ _ (1 : F)]
  refine (fun s (e : s = n - j.1) (g : Fin s -> i) (h : ∀ t, g t = u ⟨j.1 + t, by omega⟩) =>
   show _ = H (b := b) (r := j.1 + 1) _ (single g 1) by
    subst e; exact congrArg₂ (fun x y => H (b := b) (single x 1) (single y 1))
     (funext fun t : Fin (j.1 + 1) => by cases t using Fin.cases <;> rfl)
     (funext fun t => (h t).symm)) (n + 1 - (j.1 + 1)) (by omega) _ fun t =>
   (congrArg (Fin.cons a u) (Fin.ext (Nat.add_right_comm j.1 1 t.1))).trans
    (@Fin.cons_succ n (fun _ => i) a u ⟨j.1 + t.1, by omega⟩)) z
private lemma a1 (z : NC b 1) : W z = Y true z + Y false z := lE (g := Y true + Y false)
 (fun u => by
  rw [<- Fin.cons_self_tail u, sE (Fin.tail u) Fin.elim0, <- a7 b 0 _ _ (1 : F), aS,
   a0]; exact congrArg (_ + ·) (mO _ (u0 b) (u0 b))) z
private lemma aM {r s} (x : NC b r) (y : NC b s) : W (nS r s x y) = W x * W y := by classical
 have M {r} a c (u : Fin r -> i) w := let v := W (b := b) (single u 1)
  show X (mL a v) (mL c w) = mL a (X v (mL c w)) + (-1 : ℤ) ^ (r + 1) • mL c (X (mL a v) w) by
   simpa only [aA, cA, sA] using kE (f := X (mL a v) ∘ₗ mL c) (g := mL a ∘ₗ X v ∘ₗ mL c +
    (-1 : ℤ) ^ (r + 1) • (mL c ∘ₗ X (mL a v))) (fun p => by
    dsimp only [v]; simp only [cA, aA, sA, kS (b := b) p, W, lC, lS, one_smul,
     map_sum, LinearMap.sum_apply, fS, <- sum_add_distrib, mO, kM]
    refine sG rfl fun j _ => ?_
    rw [<- oL (by omega : j.1 + 1 + (p.1.1 + 1) = j + p.1.1 + 2), hC]
    simp only [map_add, mZ, aA, sA, mO, oL, smul_add, <- mul_zsmul,
     <- pow_add, dV]; exact congrArg (_ + ·) (congrArg (· • _) (eP (by
      have := j.2; rw [mul_add, mul_one]; omega)))) w
 have H0 n : ∀ {r s}, r + s = n -> ∀ (u : Fin r -> i) (v : Fin s -> i),
   W (b := b) (nS r s (single u 1) (single v 1)) = X (W (single u 1)) (W (single v 1)) := by
  have Z {s} u (v : Fin s -> i) : W (b := b) (nS 0 s (single u 1) (single v 1)) =
   X (W (single u 1)) (W (single v 1)) := by
   rw [sE u Fin.elim0, zL, aC, a0]; exact (one_mul _).symm
  induction n with
  | zero => rintro (_ | _) _ h; exacts [Z, by omega]
  | succ n ih =>
   rintro (_ | r) (_ | s) e u v; · exact Z ..
   · exact Z ..
   · rw [sE v Fin.elim0, zR, a0]; exact (mul_one _).symm
   have C {t} (q : Fin (t + 1) -> i) : (single q 1 : NC b (t + 1)) =
    c1 (b := b) t (q 0) (single (Fin.tail q) 1) := by
    conv_lhs => rw [<- Fin.cons_self_tail q]
    exact (nK t _ _ (1 : F)).symm
   let u' : NC b r := single (Fin.tail u) 1; let v' : NC b s := single (Fin.tail v) 1
   let U := c1 r (u 0) u'; let V := c1 s (v 0) v'
   have S : nS (r + 1) (s + 1) U V = nC (by omega) (c1 (r + s + 1) (u 0) (nS r (s + 1) u' V) +
    (-1 : ℤ) ^ (r + 1) • c1 (r + s + 1) (v 0) (nC (by omega : r + 1 + s = _) (nS (r + 1) s U v')))
    := by rw [<- hC, ax, cR]
   have P w : X (mL (u 0) w) (Y true V) = mL (u 0) (X w (Y true V)) := kE
    (f := X.flip (Y true V) ∘ₗ mL (u 0)) (g := mL (u 0) ∘ₗ X.flip (Y true V)) (fun p => by
     simp only [cA, LinearMap.flip_apply, kS (b := b) p, mO, Y, if_true, kM, mul_zero, pow_zero,
      one_zsmul, zR]; rfl) w
   have Q w : X (Y true U) (mL (v 0) w) = (-1 : ℤ) ^ (r + 1) • mL (v 0) (X (Y true U) w) :=
    kE (f := X (Y true U) ∘ₗ mL (v 0)) (g := (-1 : ℤ) ^ (r + 1) • (mL (v 0) ∘ₗ X (Y true U)))
     (fun p => by simp only [cA, sA, kS (b := b) p, mO, Y, if_true, kM, zL, oL, mZ,
      <- mul_zsmul, <- pow_add]; congr 2; ring) w
   rw [C u, C v, S, aC, map_add, mZ, aS, aS, aC, show U = _ from (C u).symm,
    show V = _ from (C v).symm, ih (by omega) (Fin.tail u) v, ih (by omega) u (Fin.tail v),
    show single u 1 = U from C u, show single v 1 = V from C v, aS (u 0), aS (v 0)]
   have T : X (Y true U) (Y true V) = _ := sM ..
   dsimp only [U, V, u', v'] at P Q S T ⊢
   simp only [map_add, aA, P, Q, M, smul_add, T, S, sC, mZ]; abel
 exact lE (f := W ∘ₗ (nS r s).flip y) (g := X.flip (W y) ∘ₗ W)
  (fun u => lE (f := W ∘ₗ nS r s _) (g := X _ ∘ₗ W) (H0 _ rfl u) y) x
private noncomputable def pr {a d} (f : BarCochain k F a) (g : BarCochain k F d) : KC b →ₗ[F] F :=
 lC fun p => if h : p.1.1 = a ∧ p.2.1 = d then
  f (b ∘ some ∘ p.1.2 ∘ Fin.cast h.1.symm) * g (b ∘ some ∘ p.2.2 ∘ Fin.cast h.2.symm) else 0
private lemma pO {a d r s} (f : BarCochain k F a) (g : BarCochain k F d) (x : NC b r) (y : NC b s) :
 pr f g (H x y) = if h : r = a ∧ s = d then nP a f (nC h.1 x) * nP d g (nC h.2 y) else 0 := by
 split_ifs with h; swap; · exact o2 (pr f g) 0 (fun _ _ => (kL _ _).trans (dif_neg h)) x y
 rcases h with ⟨rfl, rfl⟩; simp only [cR]; exact o2 (pr f g) (.compl₁₂ (.mul F F) (nP r f) (nP s g))
  (fun _ _ => (kL _ _).trans (by simp [pS, comp_def])) x y
private lemma pA {a d} (f : BarCochain k F a) (g : BarCochain k F d) (z : NC b (a + d)) :
 pr f g (W z) = nP (a + d) (barCup f g) z := lE (f := pr (b := b) f g ∘ₗ W)
 (g := nP _ (barCup f g)) (fun _ => by
  classical
  rw [cA, W, lC, lS, one_smul, map_sum,
   Fintype.sum_eq_single ⟨a, by omega⟩ fun _ n => by rw [pO, dif_neg (n <| Fin.ext ·.1)], pO,
   dif_pos ⟨rfl, by dsimp; omega⟩, show ∀ {m} (h : m = d) (w : Fin m -> i), nP d g (nC h
    (single w 1)) = g (b ∘ some ∘ w ∘ Fin.cast h.symm) by rintro _ rfl _; simp [cR, pS, comp_def]]
  simp only [cR, pS, bA, one_mul]; rfl) z
private lemma cN {a d} {f : BarCochain k F a} (o : IN a f) {g : BarCochain k F d} (gn : IN d g) :
 IN (a + d) (barCup f g) := fun _ j v => (bA ..).trans <| if h : j.1 < a then
 mul_eq_zero_of_left (o _ ⟨j.1, h⟩ v) _ else mul_eq_zero_of_right _ <| gn _ ⟨j.1 - a, by omega⟩ <|
  by simpa [Fin.natAdd, Nat.add_sub_cancel' (not_lt.mp h)] using v
private lemma lA (x : NC b 1) : nS 1 1 x x = 0 := sI (m := fun x => nS 1 1 x x = 0) (by simp)
 (fun c d p q => by simpa [p, q, cR] using congrArg (nS 1 1 c d + ·) (normShuf_comm b 1 1 c d))
 (by simp_all) (fun u => by
  rw [<- Fin.cons_self_tail u, <- nK 0 _ _ (1 : F), sE (Fin.tail u) Fin.elim0]
  exact (cR _).symm.trans <| (hC 0 0 ..).trans <| by rw [zL]; simp [zR, cR]) x
private lemma z2 [CharP F 2] {V : Type u} [AddCommGroup V] [Module F V] n (x : V) :
 (-1 : ℤ) ^ n • x = x := by rcases neg_one_pow_eq_or ℤ n with h | h <;>
  simp [h, <- Int.cast_smul_eq_zsmul F, CharTwo.neg_eq]
private noncomputable abbrev xC {J : Type u} [LinearOrder J] (s : J → F) (S : Finset J) : NC b #S :=
 jO #S (s ∘ S.orderEmbOfFin rfl)
private lemma xI {J : Type u} [LinearOrder J] (s : J -> F) {j : J} {S : Finset J}
 (h : ∀ x ∈ S, j < x) : xC (b := b) s (insert j S) = nC (by
 rw [card_insert_of_notMem fun m => (h j m).false, add_comm]) (nS 1 #S (g1 b (s j)) (xC s S)) := by
 have c := card_insert_of_notMem fun m => (h j m).false
 have u := orderEmbOfFin_unique c (f := Fin.cons j (S.orderEmbOfFin rfl))
  (Fin.cases (mem_insert_self ..) fun _ => mem_insert_of_mem (orderEmbOfFin_mem ..)) fun a e q => by
   cases a using Fin.cases <;> cases e using Fin.cases <;> [exact q.false.elim;
    exact h _ (orderEmbOfFin_mem ..); exact (Nat.not_lt_zero _ q).elim;
    exact (orderEmbOfFin ..).strictMono (by simpa using q)]
 refine ((fun m (e : #(insert j S) = m) => show _ = nC e.symm (jO m
  (s ∘ (insert j S).orderEmbOfFin e)) by subst e; rw [cR]) _ c).trans ?_
 rw [show s ∘ _ = Fin.cons (s j) (s ∘ S.orderEmbOfFin rfl) from
  funext fun t => by rw [Function.comp_apply, <- u]; cases t using Fin.cases <;> rfl,
  show jO (#S + 1) _ = _ from cx .., ax]
private def zP (w : KC b) := ∀ ⦃r s a d x y f g⦄,
 x ∈ ZN r ∧ y ∈ ZN s ∧ f ∈ ZB a ∧ IN a f ∧ g ∈ ZB d ∧ IN d g -> pr f g (H x y * w) = 0
private noncomputable def ZE (b : Module.Basis (Option i) k F) : Subalgebra F (KC b) where
 carrier := {w | w ∈ center F (KC b) ∧ ∀ ⦃v⦄, zP v -> zP (w * v)}
 mul_mem' {x y} f g := ⟨mul_mem f.1 g.1, fun _ h => (mA x y _).symm ▸ f.2 (g.2 h)⟩
 add_mem' f g := ⟨add_mem f.1 g.1, fun _ h _ _ _ _ _ _ _ _ q => by
  simp [add_mul, mul_add, f.2 h q, g.2 h q]⟩
 algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun _ h _ _ _ _ _ _ _ _ q => by
  simp [Algebra.algebraMap_eq_smul_one, h q]⟩
private noncomputable instance : CommRing (ZE b) :=
 { (inferInstance : Ring (ZE b)) with mul_comm u v := Subtype.ext (mC.mp u.2.1 v.1).symm }
private noncomputable def IE (b : Module.Basis (Option i) k F) : Ideal (ZE b) :=
 { carrier := {w | zP w.1}, zero_mem' := by simp [zP], smul_mem' c _ h := c.2.2 h
   add_mem' f g _ _ _ _ _ _ _ _ q := by simp [mul_add, f q, g q] }
private noncomputable abbrev qM (b : Module.Basis (Option i) k F) := Ideal.Quotient.mkₐ F (IE b)
private lemma dA (hb : b none = 1) {n f} (hf : f ∈ ZB n) (fn : IN n f) {z : NC b n} (hz : z ∈ ZN n)
 : barHHToDualNormHH b hb n (barHHMk f hf) (Submodule.Quotient.mk ⟨z, hz⟩) = nP n f z := by
 let R := barHH_normalized_rep_and_exact k F; let P := R.1 n f hf; have ⟨_, rn, h⟩ := P.choose_spec
 suffices nP n (f - P.choose) z = 0 from (eq_of_sub_eq_zero <| (lE (f := nP (b := b) n f - nP n _)
  (g := nP n (f - _)) (fun _ => by simp [pS, mul_sub]) z).trans this).symm
 cases n; · exact (h : f - _ = 0) ▸ p0 z
 obtain ⟨y, e⟩ := h; obtain ⟨_, gn, eg⟩ := R.2 _ y
  (e.symm ▸ fun v j x => by simpa [fn v j x] using rn v j x)
 rw [<- e, <- eg, af b hb gn, (hz : normDiff b _ z = 0), map_zero]
private lemma d0 : ∀ {r} {x : NC b r}, x ∈ ZN r -> normDiffExt b r x = 0
 | 0, _, _ | 1, _, _ => rfl | _ + 2, _, h => h
private noncomputable def z1 (hb : b none = 1) (x y : NC b 1) : ZE b :=
 have S {r} {z : NC b r} (hz : z ∈ ZN r) (w) : nS r 1 z w ∈ ZN (r + 1) := show normDiff b r _ = 0
  by simpa [d0 hz, show normDiffExt b 1 w = 0 from rfl, cR] using
      normDiff_normShuf b hb r 1 z w (by omega)
 ⟨H x y, oE x y even_two, fun _ h _ _ _ _ _ _ _ _ ⟨p, q, u⟩ => by rw [<- mA,
  show H _ _ * H x y = _ from kM .., smul_mul_assoc, mZ, h ⟨S p x, S q y, u⟩, smul_zero]⟩
private noncomputable abbrev q1 (hb : b none = 1) (x y : NC b 1) := qM b (z1 hb x y)
private lemma q0 (hb : b none = 1) {a c d e : NC b 1} (o : a = d ∨ c = e) :
 q1 hb a c * q1 hb d e = 0 := (map_mul (qM b) ..).symm ▸ (congrArg (qM b) <| Subtype.ext <| by
  change X _ _ = 0; rcases o with rfl | rfl <;> simp [z1, kM, lA]).trans (map_zero _)
private lemma gA {T : ℕ -> Type u} [∀ n, AddCommGroup (T n)] [∀ n, Module F (T n)]
 [DirectSum.GRing T] [DirectSum.GAlgebra F T] (f : ∀ n, BarHH k F n →ₗ[F] T n)
 (hf : ∀ n, Bijective (f n)) (h1 : f 0 GOne.one = GOne.one)
 (hm : ∀ {a d} x y, f (a + d) (barHHCup x y) = GMul.mul (f a x) (f d y)) : GA f :=
 open DirectSum in have l {n} x : lmap f (of _ n x) = of T n (f n x) := lmap_lof (R := F) ..
 have u : lmap f 1 = 1 := (l _).trans (congrArg _ h1); let e n := LinearEquiv.ofBijective _ (hf n)
 ⟨⟨u, fun x y => DirectSum.induction_on x (by simp) (fun _ _ => DirectSum.induction_on y (by simp)
  (fun _ _ => by rw [of_mul_of, l, l, l, of_mul_of, <- hm]; rfl) (by simp +contextual [mul_add]))
  (by simp +contextual [add_mul])⟩, fun _ => by simp [Algebra.algebraMap_eq_smul_one, u],
  ⟨fun _ _ h => DFinsupp.ext fun n => (hf n).1 (congrArg (· n) h), fun x =>
   ⟨lmap (fun n => (e n).symm.toLinearMap) x, DFinsupp.ext fun n => (e n).apply_symm_apply _⟩⟩⟩
section
private lemma pW (hb : b none = 1) z m :
 let Z w := z w • z1 hb (c1 0 (w 0) (u0 b)) (c1 0 (w 1) (u0 b))
 W (dW z m) = ∑ j ∈ range (m + 1), Y false (dW z j) * ∑ t ∈ range (m - j + 1), Y true (dW z t) *
  ((∏ w ∈ z.support, lP (Z w)).coeff (m - j - t)).1 := open Polynomial in by
 classical
 intro Z; let I a : NC b 1 := c1 0 a (u0 b); let _ := linearOrderOfSTO (@WellOrderingRel (Fin 2 →
  i)); let S := singleDivPow b; let L := normDivPowList b z
 let Y0 (f g : ℕ -> KC b) n := ∑ j ∈ range (n + 1), f j * g (n - j)
 have B {f} g (hf : ∀ j, f j ∈ center F (KC b)) : Y0 f g = Y0 g f := funext fun _ =>
  (sum_range_reflect _ _).symm.trans <| sG rfl fun _ q => by rw [Nat.add_sub_cancel,
   Nat.sub_sub_self (mem_range_succ_iff.mp q), (mC.mp (hf _) _).symm]
 have U f g h : Y0 (Y0 f g) h = Y0 f (Y0 g h) := funext fun _ => by
  simp only [Y0, fM, mS, mA, sum_sigma']
  exact sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩)
   (fun _ q => by simp_all; omega) (fun _ q => by simp_all; omega) (fun _ _ => by simp_all)
   (by simp) fun a q => by rw [Nat.sub_sub, add_comm a.2, Nat.sub_add_cancel (by simp_all)]
 have K u v j : S u v (j + 1) = c1 (2 * j + 1) u (c1 (2 * j) v (S u v j)) := rfl
 have Q u v a j : nS (2 * (j + 1)) 1 (S u v (j + 1)) (I a) = c1 _ u (c1 _ v (nS (2 * j) 1
  (S u v j) (I a)) - c1 _ a (c1 _ v (S u v j))) + c1 _ a (S u v (j + 1)) := by
  have s0 {t} c x : nS (t + 1) 1 (c1 t c x) (I a) = c1 _ c (nS t 1 x (I a)) + (-1 : ℤ) ^ (t + 1) •
   c1 _ a (c1 t c x) := by simpa [cR, zR] using hC t 0 c a x (u0 b)
  change nS (2 * j + 1 + 1) 1 _ _ = _; rw [K, s0, s0, Odd.neg_one_pow ⟨j, rfl⟩,
   Even.neg_one_pow ⟨j + 1, by omega⟩]; simp [<- K]; abel
 have T u v j : nS (2 * j) 1 (S u v j) (I v) = c1 _ v (S u v j) := by
  induction j with | zero => exact (zL 1 _).trans (cR _) | succ _ ih => simp [Q, ih]
 have V u v n : W (S u v n) = (∑ j ∈ range (n + 1), H (S u v j) (S u v (n - j))) +
  ∑ j ∈ range n, H (S u v j) (S u v (n - 1 - j)) * H (I u) (I v) := by
  induction n with | zero => simp [S, singleDivPow, a0]; rfl | succ n ih =>
  have P j t : H (S u v j) (S u v t) * H (I u) (I v) = H (nS _ 1 (S u v j) (I u))
   (c1 _ v (S u v t)) := (kM ..).trans (by rw [Even.neg_one_pow ⟨t, by omega⟩, one_zsmul, T])
  have W0 j : nS (2 * (j + 1)) 1 (S u v (j + 1)) (I u) =
   c1 _ u (c1 _ v (nS (2 * j) 1 (S u v j) (I u))) := by
   rw [Q, map_sub, <- K]; exact sub_add_cancel ..
  have E {r : ℕ -> ℕ} {q a d} (g : ∀ t, NC b (r t)) (x : NC b q) (e : a = d) :
   H x (g a) = H x (g d) := e ▸ rfl
  refine (aS u (c1 (2 * n) v (S u v n))).trans ?_
  rw [aS, ih]; conv_rhs => rw [congrArg₂ (· + ·) (sR _ (n + 1)) (sR _ n)]
  simp only [Y, if_true, map_add, map_sum, mO, P, W0, <- K]
  rw [show S u v 0 = u0 b from rfl, zL, cR, E (S u v) _ (Nat.sub_zero _)]; conv_rhs =>
   rw [E (fun t => c1 (2 * t) v (S u v t)) (I u) (by omega : n + 1 - 1 - 0 = n),
    sG rfl fun x _ => E (S u v) _ (by omega : n + 1 - (x + 1) = n - x),
    sG rfl fun x _ => E (fun t => c1 (2 * t) v (S u v t)) _ (by omega : _ - (x + 1) = n - 1 - x)]
  dsimp only [I]; abel
 let G d (g : ∀ j, NC b (2 * j)) j := Y d (g j); let N (P : Polynomial (ZE b)) j := (P.coeff j).1
 let M (K : List (Fin 2 -> i)) := N (K.map (lP <| Z ·)).prod
 have H0 K : (fun m => W (L K m)) = Y0 (G false (L K)) (Y0 (G true (L K)) (M K)) := by
  induction K with
  | nil => funext n; have z d j : G d (L []) (j + 1) = 0 := map_zero _
           have o d : G d (L []) 0 = 1 := by cases d <;> rfl
           cases n <;> simp [Y0, sR, z, o, M, N, coeff_one, L, normDivPowList, a0]
  | cons w K ih =>
   let f j := z w ^ j • S (w 0) (w 1) j; let E := N (lP (Z w)); let g := Y0 (G false f)
    (G true f); have D d : G d (L (w :: K)) = Y0 (G d f) (G d (L K)) := funext fun n => by
    simp only [G, Y0, sM, L, normDivPowList, map_sum, <- Fin.sum_univ_eq_sum_range]
    exact sG rfl fun j _ => by
     rw [<- sC d (by omega : 2 * j.1 + 2 * (n - j.1) = 2 * n)]
     simp only [f, map_smul, sA]; rfl
   have R s : g s = z w ^ s • ∑ j ∈ range (s + 1), H (S (w 0) (w 1) j) (S (w 0) (w 1) (s - j))
    := by simp only [g, Y0, G, f, map_smul, sL, mul_smul_comm, smul_mul_assoc, smul_smul,
           <- pow_add, fS]
          exact sG rfl fun _ q => by rw [Nat.sub_add_cancel (mem_range_succ_iff.mp q)]
   have A d h : Y0 (G d (L K)) h = Y0 h (G d (L K)) := B h fun _ => k5 ..
   rw [D, D, show M (w :: K) = Y0 E (M K) from funext fun _ => by
     simp [M, E, N, Y0, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk],
    show Y0 (Y0 (G false f) _) (Y0 (Y0 (G true f) _) (Y0 E (M K))) =
     Y0 (Y0 g E) (Y0 (G false (L K)) (Y0 (G true (L K)) (M K))) by
     simp only [g, <- U]; rw [U _ _ (G true f), A, <- U, U _ _ E, A, <- U, U _ _ E, A, <- U]]
   funext n; dsimp only [L, normDivPowList]; rw [map_sum]
   conv_rhs => change ∑ j ∈ range (n + 1), _; rw [<- Fin.sum_univ_eq_sum_range]
   refine sG rfl fun ⟨j, _⟩ _ => ?_
   rw [show z w ^ j • nC _ _ = nC (by omega) (nS _ _ (f j) (L K (n - j))) by
     simp only [f, map_smul, sA]; rfl, aC, aM, congrFun ih, show W (f j) = Y0 g E j by
     have e0 : E 0 = 1 := by dsimp only [E, N, lP]; simp
     rw [<- B (f := E) g fun t => ((lP (Z w)).coeff t).2.1, map_smul, V]; cases j with
     | zero => rw [show Y0 E g 0 = _ from sum_range_one _, e0, one_mul, R]; simp
     | succ j =>
      rw [show Y0 E g (j + 1) = E 1 * g j + E 0 * g (j + 1) by
        rw [show Y0 E g _ = _ from sR .., sR, sum_eq_zero fun _ _ => by
         dsimp only [E, N, lP]; simp [coeff_one], zero_add]; rfl, e0, one_mul,
       show E 1 = (Z w).1 by dsimp only [E, N, lP]; simp [coeff_one], <- mC.mp (Z w).2.1,
       smul_add, <- R (j + 1), add_comm, R j, <- fM, pow_succ]
      exact congrArg (· + _) (smul_mul_smul_comm (z w ^ j) _ (z w) _).symm]
 rw [dW, normDivPow, congrFun (H0 _)]; simp only [Y0, mS, G, M, N]
 simp_rw [((sort_perm_toList z.support (· ≤ ·)).map (lP <| Z ·)).prod_eq, mT]; rfl
variable {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p] {A : AdaptedPBasis k F p}
private noncomputable abbrev aD := adaptedCoordDeriv (k := k) (F := F) (p := p)
private abbrev kD := @bx
private noncomputable abbrev dC (A : AdaptedPBasis k F p) j := derivationToBarCochain (aD A j)
private noncomputable abbrev b2 (j t : A.J) : NC b 2 →ₗ[F] F := nP 2 (barCup (dC A j) (dC A t))
private noncomputable abbrev d1 (hb : b none = 1) (A : AdaptedPBasis k F p) j :=
 z1 hb (g1 b (A.sJ j)) (g1 b (A.sJ j))
private lemma dN (u : A.J) : IN 1 (dC A u) := fun _ t h => by
 fin_cases t; simpa [dC, derivationToBarCochain] using congrArg (aD A u) h
private lemma pDQ (hb : b none = 1) (U : Finset A.J) {x}
  (hx : ((adaptedKaehlerBasis A).repr (D k F x)).support ⊆ U) (y : NC b 1) :
  q1 hb (g1 b x) y = ∑ j ∈ U, aD A j x • q1 hb (g1 b (A.sJ j)) y ∧
  q1 hb y (g1 b x) = ∑ j ∈ U, aD A j x • q1 hb y (g1 b (A.sJ j)) := by
 classical
 let E := aD A; let K j := g1 b (A.sJ j)
 have H0 {n c l} (hc : c ∈ ZN n) (hl : l ∈ ZB (n + 1)) (ln : IN _ l) :
  nP _ l (nS n 1 c (g1 b x - ∑ j ∈ U, E j x • K j)) = 0 := by
  let g a := nP _ l (nS n 1 c (g1 b a))
  have G a e (t : k) : g1 b (t • a + e) = algebraMap k F t • g1 b a + g1 b e :=
   aI b hb fun f fn => by
    have u v : update ![a] 0 v = ![v] := funext (Fin.cases rfl fun j => j.elim0)
    simpa [g1, pG hb fn, u, Algebra.smul_def] using (f.map_update_add ![a] 0 _
     e).trans (by rw [<- Algebra.smul_def, f.map_update_smul, u, u, Algebra.smul_def])
  let L := Derivation.liftKaehlerDifferential ({
   toFun := g, map_add' a e := by simpa [g] using congrArg (nP _ l ∘ nS n 1 c) (G a e 1)
   map_one_eq_zero' := by simp [g, g1, bu b hb 1 1 ![1] 0 rfl]
   map_smul' t a := by
    simpa [g, Algebra.smul_def, show g1 b 0 = 0 by simpa using (G 0 0 1).symm] using
     congrArg (nP _ l ∘ nS n 1 c) (G a 0 t)
   leibniz' a e := by
    let w := normChainGen b 2 1 ![a, e]
    have h : nP _ l (nS n 1 c (normDiff b 1 w)) = 0 := by
     rw [show nS n 1 c _ = normDiff b _ ((-1 : ℤ) ^ n • nS n 2 c w) by
      simpa [d0 hc, aL b hb, <- mul_zsmul, <- pow_add, <- two_mul, pow_mul, cR] using
       (congrArg ((-1 : ℤ) ^ n • ·) (normDiff_normShuf b hb n 2 c w (by omega))).symm,
      <- af b hb ln, (hl : hochschildCoboundary k F _ l = 0), p0]
    rw [b3 b hb] at h; simp only [map_add, map_sub, map_smul, smul_eq_mul] at h
    exact sub_eq_zero.mp <| neg_eq_zero.mp <| (by
     abel : -(g (a * e) - (a * g e + e * g a)) = _).trans h } :
   Derivation k F F)
  have e := congrArg L ((adaptedKaehlerBasis A).linearCombination_repr (D k F x)).symm
  rw [linearCombination_apply, Finsupp.sum, map_sum, sum_subset hx fun _ _ m => by
   simp [nM.mp m]] at e
  simpa [L, E, g, sub_eq_zero, kD, aw] using e
 let r := g1 b x - ∑ j ∈ U, E j x • K j
 have z {u v} (o : u = r ∨ v = r) : zP (H u v) := fun _ _ _ _ _ _ f g ⟨cp, cq, hf, fn, hg, gn⟩ =>
  by rw [show H _ _ * _ = _ from kM .., mZ, pO]; split_ifs with h <;>
      [rcases h with ⟨rfl, rfl⟩; simp]; rcases o with rfl | rfl <;>
      [simp only [cR, r, H0 cp hf fn, zero_mul, smul_zero];
       simp only [cR, r, H0 cq hg gn, mul_zero, smul_zero]]
 exact ⟨by simp_rw [<- map_smul]; rw [<- map_sum]; exact Ideal.Quotient.eq.mpr (show zP _ by
   simpa [r, z1, cF, LinearMap.sub_apply, LinearMap.sum_apply, sA] using z (.inl rfl)),
  by simp_rw [<- map_smul]; rw [<- map_sum]; exact Ideal.Quotient.eq.mpr (show zP _ by
   simpa [r, z1, cF] using z (.inr rfl))⟩
variable [LinearOrder A.J]
private noncomputable abbrev cX (d : Bool) (S : Finset A.J) : KC b := Y d (xC A.sJ S)
private lemma aX (S : Finset A.J) : W (b := b) (xC A.sJ S) = ∑ U ∈ S.powerset,
 (-1 : ℤ) ^ finsetInvCount U (S \ U) • (cX false U * cX true (S \ U)) := by classical
 induction S using fI with
 | e =>
  refine (a0 (b := b)).trans ?_
  simp [cX, show xC (b := b) A.sJ ∅ = u0 b from rfl, sL, finsetInvCount]; rfl
 | s j R hj ih =>
  have N : j ∉ R := fun m => (hj j m).false
  have I d {T} (h : ∀ x ∈ T, j < x) : Y d (g1 b (A.sJ j)) * cX d T = cX d (insert j T) := by
   rw [cX, cX, xI A.sJ h, sC, sM]
  rw [xI A.sJ hj, aC, aM, a1, ih, sum_powerset_insert N]
  simp only [add_mul, mS, mul_smul_comm, smul_add, sum_add_distrib, <- mA]
  refine congrArg₂ _ (sG rfl fun U V => ?_) (sG rfl fun U V => ?_)
  · rw [sF, <- sL, smul_mul_assoc, <- mul_zsmul, <- pow_add, mA, I true fun _ m =>
     hj _ (mem_sdiff.mp m).1, insert_sdiff_of_notMem R fun m => N (mem_powerset.mp V m), show
      finsetInvCount U (insert j _) = #U + _ by rw [finsetInvCount, insert_eq, product_union,
      filter_union, card_union_of_disjoint (disjoint_left.mpr (by grind)), filter_true_of_mem
      (by grind), card_product, card_singleton, mul_one], add_comm]; rfl
  · rw [I false fun _ m => hj _ (mem_powerset.mp V m), insert_sdiff_insert,
     sdiff_insert_of_notMem N, show finsetInvCount (insert j U) _ = _ by rw [finsetInvCount,
      insert_eq, union_product, filter_union, filter_false_of_mem fun _ p => by
       have := hj _ (mem_sdiff.mp (mem_product.mp p).2).1; grind, empty_union]]; rfl
private lemma pD (hb : b none = 1) z (df : A.J →₀ F)
 (hd : ∀ j t, b2 j t z = if j = t then df j else 0) : ∃ P : Polynomial (ZE b),
 P.map (qM b).toRingHom = ∏ j ∈ df.support, lP (df j • qM b (d1 hb A j)) ∧
 ∀ m, W (dW z m) = ∑ j ∈ range (m + 1), Y false (dW z j) * ∑ t ∈ range (m - j + 1),
  Y true (dW z t) * (P.coeff (m - j - t)).1 := open Polynomial in by
 classical
 let E := aD A; let K j := g1 b (A.sJ j); let O (w : Fin 2 -> i) t := b (some (w t))
 let W0 x := ((adaptedKaehlerBasis A).repr (D k F x)).support
 let U := df.support ∪ z.support.biUnion fun w => W0 (O w 0) ∪ W0 (O w 1)
 have M {a} (S : Finset a) (g : a -> ZE b ⧸ IE b) (h : ∀ x y, g x * g y = 0) :
  lP (∑ x ∈ S, g x) = ∏ x ∈ S, lP (g x) := ((p2 S 1 (fun x => C (g x) * Polynomial.X) fun _ _ => by
   let _ : CommRing (Polynomial (ZE b ⧸ IE b)) := Polynomial.commRing
   rw [mul_mul_mul_comm, <- C_mul, h, C_0, zero_mul]).trans (by simp only [Pi.one_apply, prod_const_one, mul_one, lP, ← fM]; rw [show C (∑ x ∈ S, g x) = ∑ x ∈ S, C (g x) from S.induction_on C.map_zero' fun _ _ m e => by rw [sum_insert m, sum_insert m, C_add, e]])).symm
 have Q {x} (hx : W0 x ⊆ U) y := pDQ hb U hx y
 have B t : c1 0 t (u0 b) = g1 b (b (some t)) := aI b hb fun f fn => by
  simp only [g1, nK, pG hb fn, pS, one_mul]
  exact congrArg f (funext fun j => by fin_cases j; rfl)
 have Z {S : Type u} [CommRing S] [Module F S] (c : F) (x : S) (h : c = 0) : lP (c • x) = 1 := by
  rw [h, zero_smul, lP, C_0, zero_mul, add_zero]
 refine ⟨_, ?_, pW hb z⟩; rw [Polynomial.map_prod, prod_congr rfl fun w m => show _ =
  ∏ j ∈ U, ∏ t ∈ U, lP ((z w * E j (O w 0) * E t (O w 1)) • q1 hb (K j) (K t)) by
  have V t : W0 (O w t) ⊆ U := fun _ h => mem_union_right _ <| mem_biUnion.mpr ⟨w, m,
   by fin_cases t <;> [exact mem_union_left _ h; exact mem_union_right _ h]⟩
  rw [show (lP _).map _ = lP (z w • q1 hb (g1 b (O w 0)) (g1 b (O w 1))) by
    simp only [lP, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, B, B], (Q (V 0) _).1, fS,
   M _ _ fun _ _ => by simp only [smul_mul_smul, q0 hb (.inr rfl), smul_zero]]
  exact prod_congr rfl fun j _ => by
   rw [(Q (V 1) _).2, fS, fS, M _ _ fun _ _ => by
    simp only [smul_mul_smul, q0 hb (.inl rfl), smul_zero]]
   exact prod_congr rfl fun t _ => by rw [smul_smul, smul_smul, mA],
  Finset.prod_comm, sP rfl fun _ _ => Finset.prod_comm]
 conv_rhs => rw [prod_subset (s₂ := U) subset_union_left fun _ _ h => Z _ _ (nM.mp h)]
 refine sP rfl fun j m => ((sP rfl fun t _ => (M _ _ fun _ _ => by
  simp only [smul_mul_smul, q0 hb (.inr rfl), smul_zero]).symm.trans (by
   rw [<- Finset.sum_smul]; refine congrArg (fun c : F => lP (c • q1 hb (K j) (K t))) ?_
   rw [<- hd j t]; conv_rhs => rw [<- sum_single z]
   simp only [Finsupp.sum, b2, map_sum, pS, mA]; rfl)).trans <|
   prod_eq_single (f := fun t => lP ((if j = t then df j else 0) • q1 hb (K j) (K t))) j
    (fun _ _ n => Z _ _ (if_neg n.symm)) fun n => (n m).elim).trans (by rw [if_pos rfl])
private noncomputable abbrev cY := cartierModCycle A b
private noncomputable abbrev cL := cartierDivProdList A b
private noncomputable def fD (d : Bool) (r : A.I₁) (m : ℕ) : center F (KC b) :=
 ⟨Y d (dW (cY r) m), k5 ..⟩
private noncomputable def dP (u v : A.I₁ →₀ ℕ) : center F (KC b) :=
 u.prod (fD false) * v.prod (fD true)
private lemma tO U V (u v : A.I₁ →₀ ℕ) : cX (b := b) false U * cX true V * (dP (A := A) u v).1 =
 H (thetaCycle A b _ ⟨(U, u), rfl⟩) (thetaCycle A b _ ⟨(V, v), rfl⟩) := by classical
 let _ : LinearOrder A.I₁ := linearOrderOfSTO (@WellOrderingRel A.I₁)
 have T d S (w : A.I₁ →₀ ℕ) :
  cX (b := b) d S * (w.prod (fD d)).1 = Y d (thetaCycle A b _ ⟨(S, w), rfl⟩) := by
  let L := w.support.sort (· ≤ ·); rw [Finsupp.prod, <- mT,
   <- ((sort_perm_toList w.support (· ≤ ·)).map _).prod_eq, show (L.map fun r =>
    fD d r (w r)).prod.1 = Y d (cL w L) by
    induction L with | nil => cases d <;> rfl | cons r rs ih =>
     rw [List.map_cons, List.prod_cons, uC, ih, fD, sM]
     exact (sC d (Nat.mul_add 2 (w r) (rs.map w).sum).symm (nS _ _ _ (cL w rs))).symm, sM]
  exact (sC ..).symm
 rw [dP, uC, <- mA, mA (cX false U), mC.mp (u.prod (fD false)).2, <- mA, T false, mA, T true, sL]
variable [Algebra (ZMod p) k] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F]
private abbrev tM := thetaCycle_mem_cycles A b
private lemma eB (hb : b none = 1) n : Bijective (eH A hb n) :=
 let B := hochschildHomology_general_charP A b hb n
 let h := hochschildHomology_general_charP_apply A b hb n
 (bijective_iff_has_inverse.mpr ⟨B.constr F, fun l => B.ext fun q => (B.constr_basis F _ q).trans
  (congrArg l (h q).symm), fun f => funext fun q => (congrArg (B.constr F f) (h q).symm).trans
  (B.constr_basis F f q)⟩).comp (barHHEquivDualNormHH b hb n).bijective
private lemma e1 (hb : b none = 1) : eH A hb 0 GOne.one = GOne.one := by classical
 funext ⟨⟨S, y⟩, hq⟩; change #S + 2 * ∑ r ∈ y.support, y r = 0 at hq
 obtain rfl : S = ∅ := card_eq_zero.mp (by omega); obtain rfl : y = 0 := Finsupp.ext
  (by simpa using sum_eq_zero_iff.mp (by omega : ∑ r ∈ y.support, y r = 0))
 refine (dA hb (barConst_mem_cocycles 1) (fun _ j => j.elim0) _).trans ?_
 have c L (e : 0 + 2 * (L.map (0 : A.I₁ →₀ ℕ)).sum = 0) (h : L = []) :
  nP 0 (barConst k F 1) (nC e (nS 0 _ (u0 b) (cL 0 L))) = 1 := by
  subst h; exact (congrArg (nP 0 _) ((cR _).trans (zR 0 (u0 b)))).trans (by simp [pS, barConst])
 exact c _ _ (by simp)
private lemma pT (hb : b none = 1) {a d f g} (hf : f ∈ ZB a) (o : IN a f) (hg : g ∈ ZB d)
 (gn : IN d g) (U V) (u v : A.I₁ →₀ ℕ) : pr f g (cX (b := b) false U * cX true V * (dP u v).1) =
 if h : #U + 2 * (u.sum fun _ m => m) = a ∧ #V + 2 * (v.sum fun _ m => m) = d then
  eH A hb a (barHHMk f hf) ⟨(U, u), h.1⟩ * eH A hb d (barHHMk g hg) ⟨(V, v), h.2⟩ else 0 := by
 rw [tO, pO]; split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; rfl]; simp [cR, eH, thetaClass,
  <- dA hb hf o (tM hb ..), <- dA hb hg gn (tM hb ..)]
private lemma jh [DecidableEq A.I₁] (hb : b none = 1) {a d f g} (hf : f ∈ ZB a) (o : IN a f)
 (hg : g ∈ ZB d)
 (gn : IN d g) (q : ExtPolyIdx A.J A.I₁ (a + d)) (df : A.I₁ -> A.J →₀ F)
 (hd : ∀ r j t, b2 (b := b) j t (cY r) = if j = t then df r j else 0) :
 eH A hb (a + d) (barHHCup (barHHMk f hf) (barHHMk g hg)) q = ∑ u ∈ sB q.1.2,
  ∑ v ∈ sB (q.1.2 - u), ∑ U ∈ q.1.1.powerset, let t := q.1.2 - u - v; ∑ B ∈
   (cliffordActive df t).powerset, (-1 : ℤ) ^ finsetInvCount U (q.1.1 \ U) • cW df B t • pr f g
   (cX false U * cX true (q.1.1 \ U) * (dP u v).1 * (∏ j ∈ B, d1 hb A j).1) :=
 open Polynomial in by
 classical
 let _ : LinearOrder A.I₁ := linearOrderOfSTO (@WellOrderingRel A.I₁); set y := q.1.2
 set K := y.support
 let C (x : ZE b) : center F (KC b) := ⟨x.1, x.2.1⟩
 have D d {u : A.I₁ →₀ ℕ} (h : u.support ⊆ K) : ∏ r ∈ K, fD d r (u r) = u.prod (fD d) :=
  (prod_subset h fun r _ n => Subtype.ext <| by
   let _ : LinearOrder (Fin 2 -> i) := linearOrderOfSTO (@WellOrderingRel (Fin 2 -> i))
   change Y d (dW _ _) = _; rw [notMem_support_iff.mp n, show dW (cY r) 0 = u0 b by
     change normDivPowList b _ _ 0 = _; induction (cY (b := b) r).support.sort (· ≤ ·) with
     | nil => rfl | cons _ _ ih => simp [normDivPowList, singleDivPow, zR, cR, ih]]
   cases d <;> rfl).symm
 choose P h1 L using fun r => pD hb (cY r) (df r) (hd r)
 let Q r := ∑ j ∈ range (y r + 1), fD false r j * ∑ t ∈ range (y r - j + 1), fD true r t *
  C ((P r).coeff (y r - j - t)); have s {w} : (y - w).support ⊆ K := uM tsub_le_self
 refine ((dA hb (barCup_cocycle hf hg) (cN o gn) _).trans (pA f g _).symm).trans ?_
 rw [thetaCycle, aC, aM, show W (cL y _) = (∏ r ∈ K, Q r).1 by
   rw [<- mT, <- ((sort_perm_toList K (· ≤ ·)).map Q).prod_eq]
   induction K.sort (· ≤ ·) with | nil => exact a0 | cons r rs ih =>
    refine (aC (Nat.mul_add 2 (y r) (rs.map y).sum).symm (nS _ _ _ (cL y rs))).trans ?_
    rw [aM, ih, L r]; simp [Q, fD, C],
  show W (jO (#q.1.1) fun t => A.sJ (q.1.1.orderEmbOfFin _ t)) = _ from aX q.1.1,
  show ∏ r ∈ K, Q r = ∑ u ∈ sB y, ∑ v ∈ sB (y - u),
   dP u v * C (∏ r ∈ K, (P r).coeff ((y - u - v) r)) by
   simp only [Q]; rw [fP Subset.rfl]; refine sG rfl fun u l => ?_
   rw [prod_mul_distrib]; simp_rw [<- tsub_apply]; rw [fP (s (w := u))]
   simp_rw [prod_mul_distrib, mS, <- mA]
   exact sG rfl fun v o => Subtype.ext <| by
    simp only [dP, uC, <- D _ (uM (mB.mp l)), <- D _ ((uM (mB.mp o)).trans s)]
    let g r := (P r).coeff ((y - u - v) r)
    exact congrArg (_ * ·) (show (∏ r ∈ K, C (g r)).1 = (∏ r ∈ K, g r).1 by
     rw [<- mT, <- mT]; induction K.toList with
     | nil => rfl
     | cons _ _ ih => simp only [List.map_cons, List.prod_cons, uC, ih]; rfl)]
 simp only [cF, uC, map_sum, mS, fM, smul_mul_assoc, mZ, <- mA, <- fS]
 refine sG rfl fun u _ => sG rfl fun v _ => sG rfl fun U _ => congrArg _ ?_
 set t := y - u - v; have e := (Ideal.Quotient.eq.mp (show (qM b).toRingHom (∏ r ∈ K,
  (P r).coeff (t r)) = qM b (∑ B ∈ (cliffordActive df t).powerset, cW df B t • ∏ j ∈ B, d1 hb A j)
  by rw [map_prod, sP rfl fun r _ => by rw [<- coeff_map, h1 r],
      <- prod_subset (show t.support ⊆ K from (uM tsub_le_self).trans s) fun _ _ n => by
       simp [nM.mp n, coeff_zero_eq_eval_zero, eval_prod, lP],
      sP rfl fun r m => congrArg (Polynomial.coeff · (t r))
       (prod_subset (subset_biUnion_of_mem (fun x => (df x).support) m) fun _ _ n => by
        simp [lP, nM.mp n]), cG df _ (fun _ => q0 hb (.inl rfl)) _
       Subset.rfl]; rw [map_sum]; exact sG rfl fun _ _ => by rw [map_smul, map_prod]) :
   _ ∈ IE b)
  ⟨tM hb _ ⟨(U, u), rfl⟩, tM hb _ ⟨(q.1.1 \ U, v), rfl⟩, hf, o, hg, gn⟩
 change pr f g (_ * (_ - _)) = 0 at e; rw [<- tO (A := A), mul_sub, map_sub, sub_eq_zero] at e
 rw [e]; simp [mS]
private lemma eO (hb : b none = 1) (hp2 : p ≠ 2) {a d} (x : BarHH k F a) (y : BarHH k F d) :
 eH A hb (a + d) (barHHCup x y) = extPolyMul (eH A hb a x) (eH A hb d y) := by classical
 have O : p.Prime := Fact.out; rcases O.eq_two_or_odd'.resolve_left hp2 with ⟨m, hm⟩
 have S : ∑ l ∈ Ico 1 p, (l : F) = 0 := by
  simpa using (congrArg ((↑) : ℕ -> F) (sum_eq_sum_Ico_succ_bot O.pos (·))).symm.trans
   ((CharP.cast_eq_zero_iff F p _).mpr ⟨m, by rw [Nat.Ico_zero_eq_range, sum_range_id,
    show p - 1 = 2 * m by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]⟩)
 obtain ⟨⟨f, hf⟩, fn, rfl⟩ := nR hb a x; obtain ⟨⟨g, hg⟩, gn, rfl⟩ := nR hb d y
 refine funext fun q => (jh hb hf fn hg gn q 0 fun r j t => by
  simp only [cY, cartierModCycle, if_neg hp2, cartierCycle, Finsupp.sum, cartierElemChain, map_neg,
   map_sum, map_smul, b2, pG hb (cN (dN j) (dN t)), Finsupp.coe_zero, Pi.zero_apply, ite_self,
   neg_eq_zero, one_mul, smul_eq_mul, bA]
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_; let c := b₁Coeff A r u
  refine Eq.trans (b := ∑ l ∈ Ico 1 p, (l : F) * (c ^ (p - 2) * (aD A j c * aD A t c)))
   (sG rfl fun l h => ?_) (by rw [<- fM, S, zero_mul]); have := mem_Ico.mp h
  change c ^ (p - 1 - l) * (aD A j c * aD A t (c ^ l)) = _; rw [Derivation.leibniz_pow,
   nsmul_eq_mul, smul_eq_mul, show p - 2 = p - 1 - l + (l - 1) by omega, pow_add]; ring).trans ?_
 simp only [cliffordActive, Pi.zero_apply, Finsupp.support_zero,
  show ∀ s : Finset A.I₁, s.biUnion (fun _ => (∅ : Finset A.J)) = ∅ by intro; ext; simp,
  powerset_empty, mul_one, sum_singleton, b6, prod_empty, OneMemClass.coe_one,
  ite_smul, one_smul, zero_smul]
 rw [sG rfl fun u _ => sum_eq_single (q.1.2 - u) (fun _ h n => sum_eq_zero fun _ _ => by
   rw [if_neg (n <| le_antisymm (mB.mp h) <| tsub_eq_zero_iff_le.mp ·), smul_zero]) fun h =>
   (h (mB.mpr le_rfl)).elim, Finset.sum_comm, <- sum_attach, sG rfl fun _ _ => (sum_attach ..).symm,
   extPolyMul]
 refine sG rfl fun U _ => sG rfl fun u _ => ?_
 rw [tsub_self, if_pos rfl, pT hb hf fn hg gn]; by_cases r : #U.1 + 2 * (u.1.sum fun _ m => m) = a
 · rw [dif_pos ⟨r, extPolyMul_snd_deg q U u r⟩, dif_pos r]; rfl
 · rw [dif_neg (r ∘ And.left), dif_neg r, zsmul_zero]
lemma oG (A : AdaptedPBasis k F p) [LinearOrder A.J] (hp2 : p ≠ 2) (hb : b none = 1) :
 GA (eH A hb) := gA _ (eB hb) (e1 hb) (eO hb hp2)
end
section
variable [Fact (Nat.Prime 2)] [CharP k 2] [CharP F 2] [Algebra (ZMod 2) k] [Algebra (ZMod 2) F]
 [IsScalarTower (ZMod 2) k F] (A : AdaptedPBasis k F 2) [LinearOrder A.J] (hb : b none = 1)
private lemma cU {a d} (x : BarHH k F a) (y : BarHH k F d) : cH5 A hb (a + d) (barHHCup x y)
 = cliffordPolyMul (frobeniusCartierMatrix A) (cH5 A hb a x) (cH5 A hb d y) := by classical
 set M := frobeniusCartierMatrix A; let E := aD A
 let _ : CommRing (KC b) := { (inferInstance : Ring (KC b)) with
  mul_comm x y := kE (f := X x) (g := X.flip x) (fun q => let Q : KC b := single q 1
   kE (f := X.flip Q) (g := X Q) (fun p => by
    rw [LinearMap.flip_apply, kS (b := b) p, show Q = _ from kS (b := b) q, kM, kM,
     <- oL (add_comm ..), <- oR (add_comm ..)]; simp only [normShuf_comm, z2 (F := F)]) x) y }
 have K s : ∀ S, cX (b := b) (A := A) s S = ∏ j ∈ S, Y s (g1 b (A.sJ j)) := fI
  (by cases s <;> rfl) fun _ _ h ih => by
   rw [prod_insert fun m => (h _ m).false, <- ih, cX, xI A.sJ h, sC, sM]
 have N s P Q : cX (b := b) (A := A) s P * cX s Q = if Disjoint P Q then cX s (P ∪ Q) else 0 := by
  simp only [K]; split_ifs with h; · exact (prod_union h).symm
  obtain ⟨_, p, q⟩ := not_disjoint_iff.mp h; rw [<- Finset.mul_prod_erase _ _ p,
   <- Finset.mul_prod_erase _ _ q, mul_mul_mul_comm, sM, lA, map_zero, zero_mul]
 have G r u v : b2 (b := b) u v (cY r) = if u = v then M r u else 0 := by
  let c := b₁Coeff A r; let J := cartierActiveJ A r
  let T j t := ∑ x ∈ c.support, algebraMap k F (pMonom A.b₀ x.1) * E j (c x) * E t (c x)
  have I j t : (if (j, t) ∈ (J ×ˢ J).filter (fun q => q.1 < q.2) then T j t else 0) =
   if j < t then T j t else 0 := by
   by_cases h : j < t <;> simp only [mem_filter, h, and_true, and_false, if_false]
   exact ite_eq_left_iff.mpr fun m => (sum_eq_zero fun x _ => by
    simp only [J, cartierActiveJ, mem_product, mem_biUnion, mem_support_iff, kD, not_and_or,
     not_exists] at m; rcases m with m | m <;> have := m x <;> simp_all [c, E]).symm
  have L x y : b2 (b := b) u v (jO 2 ![x, y]) = E u x * E v y + E u y * E v x := by
   have n : (1 : Equiv.Perm (Fin 2)) ≠ .swap 0 1 := mt (Equiv.congr_fun · 0) (by simp)
   rw [b2, au b hb (cN (dN u) (dN v)), <- eq_univ_of_card {1, .swap 0 1}
    (by simp [card_pair n, Fintype.card_perm]), sum_pair n]
   have B a c : barCup (dC A u) (dC A v) ![a, c] = E u a * E v c := bA ..
   simp [CharTwo.neg_eq, B]
  unfold cY cartierModCycle cartierCycle; rw [if_pos rfl]
  simp only [Finsupp.sum, cartierElemChain, show Ico 1 2 = {1} from rfl, sum_singleton, tsub_self,
   pow_zero, one_smul, pow_one, map_add, map_neg, CharTwo.neg_eq, map_sum, map_smul, smul_eq_mul,
   L, show ∀ t w, E t (A.sJ w) = if w = t then 1 else 0 from fun _ _ => by simp [E,
    <- kD, <- aw, single_apply], b2,
   pG hb (cN (dN u) (dN v)), bA, one_mul, mul_ite, mul_one, mul_zero, mul_add,
   sum_add_distrib, <- ite_and, <- mA, and_comm, <- Prod.mk.injEq, Prod.mk.eta, Finset.sum_ite_eq']
  rw [I, I, show T v u = T u v from sG rfl fun _ _ => mul_right_comm ..]
  change T u v + ((if u < v then T u v else 0) + if v < u then T u v else 0) = _
  rcases lt_trichotomy u v with h | rfl | h <;> [simp [h, not_lt.mpr h.le, h.ne,
    CharTwo.add_self_eq_zero]; simp only [lt_self_iff_false, ↓reduceIte, add_zero];
    simp [h, not_lt.mpr h.le, h.ne', CharTwo.add_self_eq_zero]]
  exact ((frobeniusCartierMatrix_apply A r u).1.trans (sG rfl fun _ _ => by ring)).symm
 obtain ⟨⟨f, hf⟩, fn, rfl⟩ := nR hb a x; obtain ⟨⟨g, hg⟩, gn, rfl⟩ := nR hb d y
 set fa := cH5 A hb a (barHHMk f hf); set gd := cH5 A hb d (barHHMk g hg)
 refine congrArg CliffordExtPolyTerm.mk <| funext fun q => ((jh hb hf fn hg gn q M G).trans
  (sG rfl fun u _ => sG rfl fun v _ => ?_)).trans
  (bd M fa gd q).symm
 set S := q.1.1; set t := q.1.2 - u - v; simp only [z2 (F := F), smul_eq_mul]
 let w X Y := if h : #X + 2 * u.sum (fun _ m => m) = a ∧ #Y + 2 * v.sum (fun _ m => m) = d then
  cW M (X ∩ Y) t * fa.coeff ⟨(X, u), h.1⟩ * gd.coeff ⟨(Y, v), h.2⟩ else 0
 rw [sG rfl fun U V => (sG rfl fun B _ => show _ = if Disjoint S B then
   w (U ∪ B) (S \ U ∪ B) else 0 by
   have D : Disjoint S B ↔ Disjoint U B ∧ Disjoint (S \ U) B := by
    have := mem_powerset.mp V; simp [disjoint_left]; grind
   rw [show (∏ j ∈ B, d1 hb A j).1 = cX false B * cX true B by
     simp [d1, z1, SubmonoidClass.coe_finsetProd, K, <- prod_mul_distrib, sL],
    show cX false U * cX true (S \ U) * (dP u v).1 * _ =
     cX false U * cX false B * (cX true (S \ U) * cX true B) * (dP u v).1 by ring, N, N]
   by_cases h : Disjoint S B <;> simp only [h, D.mp, if_true, if_false]
   · rw [pT hb hf fn hg gn]; split_ifs with l <;> [simp [w, l, fa, gd, cH5, mA, show
      (U ∪ B) ∩ (S \ U ∪ B) = B by ext; have := disjoint_left.mp h; grind]; simp [w, l]]
   · rcases not_and_or.mp (D.not.mp h) with c | c <;> simp [c]).trans (sum_filter ..).symm,
  sum_sigma', ← sum_filter]
 refine sum_bij' (fun p _ => (p.1 ∪ p.2, S \ p.1 ∪ p.2)) (fun P _ => ⟨P.1 \ P.2, P.1 ∩ P.2⟩)
  ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> rintro ⟨_, _⟩ _ <;>
  simp_all [disjoint_left, subset_iff, Finset.ext_iff, mem_symmDiff] <;> grind
lemma eG : GA (cH5 A hb) := gA _ (fun n => Bijective.comp (g := CliffordExtPolyTerm.mk)
  ⟨fun _ _ => congrArg CliffordExtPolyTerm.coeff, fun x => ⟨x.1, rfl⟩⟩ (eB hb n))
 (congrArg _ (e1 hb)) (cU A hb)
end
end
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
/-- Odd `HH*`. -/
noncomputable def hochschildCohomology_general_oddCharP {p : ℕ} [Fact p.Prime] [CharP k p]
 [CharP F p] (hp2 : p ≠ 2) (A : AdaptedPBasis k F p) [LinearOrder A.J] :
 (⨁ n : ℕ, HH k F n) ≃ₐ[F] CompletedExtPolySeries F A.J A.I₁ :=
 let _ := ZMod.algebra k p; let _ := ZMod.algebra F p
 have : IsScalarTower (ZMod p) k F := .of_algebraMap_eq' (RingHom.ext_zmod ..)
 let hb := (exists_normBasis k F).choose_spec.choose_spec; mG (eH A hb) (oG A hp2 hb)
/-- Even `HH*`. -/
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
private abbrev MS := @IsMacLaneSeparable
private abbrev cI := @charP_of_injective_algebraMap
private abbrev sZ := isMacLaneSeparable_of_charZero
private abbrev sK := isMacLaneSeparable_infRatFunc
private noncomputable abbrev sS := @symplecticSeries
private lemma m0 {A B : ℕ -> Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
 (f : (⨁ n, A n) →+ ⨁ n, B n) (hf : ∀ n a, ∃ c, f (of A n a) = of B n c) {x} (hx : x 0 = 0) :
 f x 0 = 0 := by classical
 rw [<- sum_support_of x, map_sum, DFinsupp.finsetSum_apply]; exact sum_eq_zero fun n _ => by
  cases n <;> [simp [hx]; (obtain ⟨_, c⟩ := hf _ (x _); rw [c, of_eq_of_ne _ _ _ (by omega)])]
private lemma dG {A B : ℕ -> Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
 (e : (⨁ n, A n) ≃+ ⨁ n, B n) (he : ∀ n a, ∃ c, e (of A n a) = of B n c) (x) :
 e x 0 = 0 ↔ x 0 = 0 := ⟨fun h => by
 classical
 obtain ⟨_, c⟩ := he 0 (x 0); have u : e (x - of A 0 (x 0)) 0 = 0 :=
  m0 e.toAddMonoidHom he (by simp)
 rw [map_sub, DirectSum.sub_apply, h, c, of_eq_same, zero_sub, neg_eq_zero] at u
 have v := congrArg (· 0) (e.injective (c.trans (by rw [u, map_zero, <- map_zero e])))
 rwa [of_eq_same, DirectSum.zero_apply] at v, m0 e.toAddMonoidHom he⟩
section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
private lemma c0 (c : ringChar k = 0) : CharZero k :=
 @CharP.charP_to_charZero k _ (c ▸ ringChar.charP k)
private noncomputable abbrev hA (hs : MS k F) := @hochschildCohomology_hkr_algebra k F _ _ _ hs
private lemma hO (hs : MS k F) n x : hA hs (of _ n x) =
 of _ n (barHHToAltForm k F n (yonedaLinearEquivBarHH k F n x)) :=
 (congrArg (lmap _) (yonedaAlgebraEquivBarCohomology_of k F n x)).trans (lmap_lof (R := F) ..)
private lemma k0 (hs : MS k F) (x) : hA hs x 0 = 0 ↔ x 0 = 0 :=
 dG (hA hs).toAddEquiv (fun n a => ⟨_, hO hs n a⟩) x
private lemma fN (hs : MS k F) (hF : Module.Finite F (Ω[F⁄k]))
 (f : Fin (Module.finrank F (Ω[F⁄k]) + 1) -> ⨁ n : ℕ, HH k F n) (hf : ∀ j, f j 0 = 0) :
 (List.ofFn f).prod = 0 := (hA hs).injective <| (map_list_prod (hA hs).toRingHom _).trans <|
 (@bB _ _ _ _ _ hF _ (by simp [k0, hf])
  (by simp)).trans (map_zero _).symm
private lemma fQ (hs : MS k F) (hF : Module.Finite F (Ω[F⁄k])) {x : ⨁ n : ℕ, HH k F n}
 (h0 : x 0 = 0) : x ^ (Module.finrank F (Ω[F⁄k]) + 1) = 0 := by
 simpa [List.ofFn_const, pow_succ'] using fN hs hF (fun _ => x) fun _ => h0
private lemma iN p [Fact p.Prime] [CharP k p] (hns : ¬ MS k F) :
 ∃ x : ⨁ n : ℕ, HH k F n, x 0 = 0 ∧ ¬ IsNilpotent x := by
 have := cI (algebraMap k F).injective p
 let _ := ZMod.algebra k p; let _ := ZMod.algebra F p
 have : IsScalarTower (ZMod p) k F := .of_algebraMap_eq' (RingHom.ext_zmod ..)
 let B := Module.Basis.ofVectorSpace F (ImperfectionModule k F p)
 obtain ⟨v, w⟩ := @exists_ne _ (not_subsingleton_iff_nontrivial.mp fun h =>
  let ⟨A⟩ := exists_adaptedPBasis k F p; hns ((isMacLaneSeparable_iff_imperfection A).2.mpr h)) 0
 obtain ⟨j, u⟩ := not_forall.mp (w <| B.repr.injective <| Finsupp.ext ·)
 exact ⟨of _ 2 (wittEmbed k F p (B.coord j)), of_eq_of_ne 2 0 _ (by omega),
  (wittEmbed_injective_and_not_isNilpotent k F p).2 _ fun h => u (by simpa using congrArg (· v) h)⟩
end
/-- HKR series. -/
noncomputable def hochschildCohomology_genRatFunc (k I : Type u) [Field k] [LinearOrder I] :
 (⨁ n : ℕ, HH k (GenRatFunc k I) n) ≃ₐ[GenRatFunc k I]
  CompletedExteriorSeries (GenRatFunc k I) I :=
 (@hochschildCohomology_hkr_algebra k _ _ _ _ (isMacLaneSeparable_genRatFunc k I)).trans
  (altAlgebraEquivSeries (genRatFuncKaehlerBasis k I))
/-- Degree zero. -/
lemma hochschildCohomology_genRatFunc_degree (k I : Type u) [Field k] [LinearOrder I]
 (n : ℕ) (x : HH k (GenRatFunc k I) n) (m : ℕ) (hm : m ≠ n) :
 hochschildCohomology_genRatFunc k I (of (HH k (GenRatFunc k I)) n x) m = 0 := by
 rw [hochschildCohomology_genRatFunc, AlgEquiv.trans_apply, hO,
  show altAlgebraEquivSeries _ (of _ n _) = of _ n _ from lmap_lof (f := altFormToSeries _) n _,
  of_eq_of_ne _ _ _ hm]
/-- `HH*` iso. -/
noncomputable def hochschildCohomology_infRatFunc (k : Type u) [Field k] :
 (⨁ n : ℕ, HH k (InfRatFunc k) n) ≃ₐ[InfRatFunc k]
  CompletedExteriorSeries (InfRatFunc k) (ULift.{u} ℕ) :=
 hochschildCohomology_genRatFunc k (ULift.{u} ℕ)
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
/-- Zero Kaehler. -/
theorem separable_kaehlerZero_hh_vanishing (hsep : IsMacLaneSeparable k F)
 (hΩ : Subsingleton (Ω[F⁄k])) (n : ℕ) (hn : 1 ≤ n) : Subsingleton (HH k F n) :=
 (@hhEquivAltForm k F _ _ _ hsep n).subsingleton_congr.mpr ⟨fun a c => AlternatingMap.ext fun _ =>
  (a.map_coord_zero ⟨0, hn⟩ (sE ..)).trans (c.map_coord_zero ⟨0, hn⟩ (sE ..)).symm⟩
/-- Perfect `F`. -/
theorem perfect_target_hh_vanishing (p : ℕ) [hp : Fact p.Prime] [CharP k p] [CharP F p]
 [PerfectField F] (hsep : IsMacLaneSeparable k F) (n : ℕ) (hn : 1 ≤ n) : Subsingleton (HH k F n) :=
 separable_kaehlerZero_hh_vanishing k F hsep ((Submodule.subsingleton_iff F).mp <|
  subsingleton_of_bot_eq_top <| top_unique <| KaehlerDifferential.span_range_derivation k F ▸
  Submodule.span_le.mpr <| by
   rintro _ ⟨x, rfl⟩; obtain ⟨y, rfl⟩ := surjective_frobenius F p x
   have := (KaehlerDifferential.D k F).leibniz_pow y p
   rwa [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul] at this) n hn
/-- Exterior map. -/
noncomputable def exteriorDerToHH
 (hsq : ∀ D : Derivation k F F, (of (HH k F) 1 (derivationEquivHHOne k F D)) ^ 2 = 0) :
 ExteriorAlgebra F (Derivation k F F) →ₐ[F] ⨁ n : ℕ, HH k F n :=
 ExteriorAlgebra.lift F ⟨lof F ℕ (HH k F) 1 ∘ₗ (derivationEquivHHOne k F).toLinearMap,
  fun D => (sq _).symm.trans (hsq D)⟩
/-- Odd square zero. -/
lemma separable_derivation_sq_zero (hsep : IsMacLaneSeparable k F) (D : Derivation k F F) :
 (of (HH k F) 1 (derivationEquivHHOne k F D)) ^ 2 = 0 :=
 (hA hsep).injective <| by rw [map_pow, map_zero, hO]; exact altAlgebra_odd_sq_zero odd_one _
/-- Generation. -/
theorem exteriorDerToHH_injective_and_generation (hsep : IsMacLaneSeparable k F) :
 let ι := exteriorDerToHH k F (separable_derivation_sq_zero k F hsep)
 Injective ι ∧ ((Bijective ι ↔ adjoin F (range (of (HH k F) 1)) = ⊤) ∧
  (adjoin F (range (of (HH k F) 1)) = ⊤ ↔ ∃ N : ℕ, adjoin F (⋃ i ≤ N, range (of (HH k F) i)) = ⊤) ∧
  ((∃ N : ℕ, adjoin F (⋃ i ≤ N, range (of (HH k F) i)) = ⊤) ↔ Module.Finite F (Ω[F⁄k]))) :=
 open ExteriorAlgebra KaehlerDifferential in by
 intro f; let H := @hhEquivAltForm k F _ _ _ hsep
 obtain ⟨e, he⟩ : ∃ e : (⨁ n, HH k F n) ≃ₐ[F] ⨁ n, AltForm F (Ω[F⁄k]) n,
  ∀ n x, e (of _ n x) = of _ n (H n x) := ⟨hA hsep, hO hsep⟩
 let L := linearMapEquivDerivation k F (M := F); let X : ExteriorAlgebra F _ ≃ₐ[F] _ := .ofAlgHom
  (map L.symm.toLinearMap) (map L.toLinearMap) (hom_ext <| LinearMap.ext (by simp))
  (hom_ext <| LinearMap.ext (by simp))
 have C : (e ∘ f : _ → _) = exteriorDualToAlt F _ ∘ X := funext <| AlgHom.congr_fun <| hom_ext
  (f := e.toAlgHom.comp f) (g := (exteriorDualToAlt F _).comp X.toAlgHom) <| LinearMap.ext fun D =>
   by change e (f (.ι F D)) = exteriorDualToAlt F _ (X (.ι F D))
      simp only [f, exteriorDerToHH, lift_ι_apply, X, AlgEquiv.ofAlgHom_apply, map_apply_ι,
       exteriorDualToAlt, cA, lof_eq_of, LinearEquiv.coe_coe, he,
       derivationEquivHHOne, H, hhEquivAltForm, LinearEquiv.trans_apply,
       LinearEquiv.apply_symm_apply, LinearEquiv.ofBijective_apply]
      exact congrArg _ (eq_of_sub_eq_zero <| bf (k := k) fun v => sub_eq_zero.mpr
       <| (aE ⟨derivationToBarCochain D, _⟩ v).trans <| by
        simp [altOfDual, L, sE _ (Equiv.refl _), derivationToBarCochain,
         linearMapEquivDerivation_symm_apply])
 obtain ⟨b, y, z⟩ := exteriorDualToAlt_bijective_and_generation (F := F) (V := Ω[F⁄k])
 have A {S T} (h : e '' S = T) : adjoin F S = ⊤ ↔ adjoin F T = ⊤ := by
  rw [<- h, show ⇑e = e.toAlgHom from rfl, <- AlgHom.map_adjoin]
  exact ⟨(· ▸ top_unique fun y _ => ⟨_, trivial, e.apply_symm_apply y⟩), fun q => top_unique
   fun x _ => by obtain ⟨_, m, u⟩ := q.ge (trivial : e x ∈ ⊤); exact e.injective u ▸ m⟩
 have I n : e '' range (of (HH k F) n) = {z | ∃ a, z = of _ n a} := Set.ext fun _ =>
  ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, he n x⟩,
   by rintro ⟨a, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (he n _).trans (congrArg _ ((H n).apply_symm_apply a))⟩⟩
 have U := (A (I 1)).trans y
 have V := (exists_congr fun N => A (S := ⋃ n ≤ N, range (of _ n))
  (T := {w | ∃ n ≤ N, ∃ a, w = of _ n a}) (by simp only [image_iUnion, I]; ext; simp)).trans z
 exact ⟨.of_comp (f := e) (C.symm ▸ (exteriorDualToAlt_injective F _).comp X.injective),
  (e.bijective.of_comp_iff' f).symm.trans ((C ▸ X.bijective.of_comp_iff _).trans
   (b.trans U.symm)), U.trans V.symm, V⟩
end
/-- Not finite-gen. -/
theorem infRatFunc_not_finitely_deg_generated (k : Type u) [Field k] (N : ℕ) :
 adjoin (InfRatFunc k) (⋃ i ≤ N, range (of (HH k (InfRatFunc k)) i)) ≠ ⊤ := fun h =>
 Module.not_finite_of_infinite_basis (genRatFuncKaehlerBasis k (ULift.{u} ℕ))
  ((exteriorDerToHH_injective_and_generation k _ (sK k)).2.2.2.mp ⟨N, h⟩)
section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
/-- `p`-power zero. -/
theorem separable_charP_pow_prime_zero (p : ℕ) [hp : Fact p.Prime] [CharP k p]
 (hsep : IsMacLaneSeparable k F) (x : ⨁ n : ℕ, HH k F n) (hx0 : x 0 = 0) : x ^ p = 0 := by classical
 have := cI (algebraMap k F).injective p
 have o := (k0 hsep x).mpr hx0; apply (hA hsep).injective; rw [map_pow, map_zero]
 set y := hA hsep x; let f n : AltAlgebra F (Ω[F⁄k]) := of _ n (y n)
 have C {n} (h : Even n) j : Commute (f n) (f j) := (altAlgebra_of_mul_of_comm (y j) (y n)).trans
  (by rw [mul_comm, (h.mul_right j).neg_one_pow, one_zsmul])
 have P {a c : AltAlgebra F (Ω[F⁄k])} (h : Commute a c) : (a + c) ^ p = a ^ p + c ^ p := by
  rw [h.add_pow_prime_eq hp.1, <- map_natCast (algebraMap F _), CharP.cast_eq_zero]; simp
 rw [<- sum_support_of y, <- y.support.sum_filter_add_sum_filter_not Even f, P (.sum_left _ _ _
  fun _ h => .sum_right _ _ _ fun _ _ => C (mem_filter.mp h).2 _), ← sum_attach, show ∀ s : Finset
   {n ∈ y.support | Even n}, (∑ n ∈ s, f n.1) ^ p = 0 from fun s => s.induction_on
   (zero_pow hp.1.ne_zero) fun n _ m ih => let ⟨u, v⟩ := mem_filter.mp n.2; by rw [sum_insert m,
    P (.sum_right _ _ _ fun _ _ => C v _), altAlgebra_even_pow_prime_zero p v (Nat.pos_of_ne_zero
     fun z => (y.mem_support_toFun _).mp u (z ▸ o)), ih, add_zero], zero_add,
  ← Nat.add_sub_cancel' hp.1.two_le, pow_add, sq, sum_mul_sum, ← sum_product', sum_involution
   (fun q _ => q.swap) (fun q h => by
    simp only [mem_product, mem_filter, Nat.not_even_iff_odd] at h
    simp [f, altAlgebra_of_mul_of_comm (y q.2) (y q.1), (h.2.2.mul h.1.2).neg_one_pow])
   (fun q h z e => z <| (Prod.mk.inj e).1.symm ▸ sq (f q.1) ▸ altAlgebra_odd_sq_zero
    (Nat.not_even_iff_odd.mp (mem_filter.mp (mem_product.mp h).1).2) _) (by simp +contextual)
   fun _ _ => rfl, zero_mul]
private abbrev pZ := separable_charP_pow_prime_zero
/-- `p`-nilpotence. -/
theorem separable_charP_nilpotence (p : ℕ) [Fact p.Prime] [CharP k p]
 (hsep : IsMacLaneSeparable k F) (x : ⨁ n : ℕ, HH k F n) (hx0 : x 0 = 0) : IsNilpotent x :=
 ⟨p, pZ k F p hsep x hx0⟩
/-- Square zero. -/
theorem separable_charTwo_sq_zero [CharP k 2] (hsep : IsMacLaneSeparable k F)
 (x : ⨁ n : ℕ, HH k F n) (hx0 : x 0 = 0) : x ^ 2 = 0 :=
 let _ := Fact.mk Nat.prime_two; pZ k F 2 hsep x hx0
/-- Non-nilpotent. -/
theorem nonNilpotent_iff_general :
 (∃ x : ⨁ n : ℕ, HH k F n, x 0 = 0 ∧ ¬ IsNilpotent x) ↔
  (ringChar k = 0 ∧ ¬ Module.Finite F (Ω[F⁄k])) ∨ (ringChar k ≠ 0 ∧ ¬ IsMacLaneSeparable k F) := by
 rcases CharP.exists k with ⟨_ | p, _⟩
 · have := CharP.charP_to_charZero k; have := charZero_of_injective_algebraMap
    (algebraMap k F).injective; have hs := sZ k F
   rw [ringChar.eq k 0]; refine by simpa using ⟨fun ⟨_, z, w⟩ hf => w ⟨_, fQ hs hf z⟩, fun hi => by
    obtain ⟨q, m, E, _, M, _⟩ := aN hi; set e := hA hs
    exact ⟨e.symm (m (sS F)), (k0 hs _).mp <| (e.apply_symm_apply _).symm ▸
      m0 m.toAddMonoidHom M (of_eq_of_ne 2 0 _ (by omega)), fun ⟨l, h⟩ =>
     symplecticSeries_not_isNilpotent F ⟨l, by simpa [<- map_pow, E] using congrArg (q ∘ e) h⟩⟩⟩
 · have := Fact.mk ((CharP.char_is_prime_or_zero k _).resolve_right p.succ_ne_zero)
   rw [ringChar.eq k (p + 1)]
   simpa using ⟨fun ⟨x, z, w⟩ hs => w (separable_charP_nilpotence k F _ hs x z), iN _⟩
private abbrev nG := nonNilpotent_iff_general
/-- Nilpotent ideal. -/
theorem augmentationIdeal_nilpotent_iff :
 (∃ N : ℕ, ∀ f : Fin N → ⨁ n : ℕ, HH k F n, (∀ i, f i 0 = 0) → (List.ofFn f).prod = 0) ↔
  (IsMacLaneSeparable k F ∧ Module.Finite F (Ω[F⁄k])) := by
 refine ⟨fun ⟨N, H⟩ => ?_, fun ⟨hs, hf⟩ => ⟨_, fN hs hf⟩⟩
 have hs := of_not_not fun hns => let ⟨x, z, w⟩ := (nG k F).mpr (.inr ⟨fun c =>
   have := c0 c; hns (sZ k F), hns⟩)
  w ⟨N, by simpa [List.ofFn_const] using H (fun _ => x) fun _ => z⟩
 refine ⟨hs, of_not_not fun hi => ?_⟩; set e := hA hs
 obtain ⟨q, m, E, _, M, _⟩ := aN hi
 obtain ⟨g, z, w⟩ := extSeries_unbounded_products F N; exact w (by
  simpa [map_list_prod, List.map_ofFn, comp_def, E] using congrArg (q ∘ e) (H (e.symm ∘ m ∘ g)
   fun j => (k0 hs _).mp <| (e.apply_symm_apply _).symm ▸ m0 m.toAddMonoidHom M (z j)))
/-- Bounded power. -/
theorem augmentationIdeal_bounded_nilpotence_iff :
 (∃ N : ℕ, ∀ x : ⨁ n : ℕ, HH k F n, x 0 = 0 → x ^ N = 0) ↔
  ((ringChar k = 0 ∧ Module.Finite F (Ω[F⁄k])) ∨ (ringChar k ≠ 0 ∧ IsMacLaneSeparable k F)) := by
 refine ⟨fun ⟨N, H⟩ => ?_, fun h => h.elim (fun ⟨c, hf⟩ => have := c0 c; ⟨_, fun _ =>
  fQ (sZ k F) hf⟩) fun ⟨c, hs⟩ => have := Fact.mk ((CharP.char_is_prime_or_zero k _).resolve_right
   c)
   have := ringChar.charP k; ⟨_, pZ k F _ hs⟩⟩
 have := mt (nG k F).mpr fun ⟨x, z, w⟩ => w ⟨N, H x z⟩; grind
end
section
variable (k : Type u) [Field k]
/-- Divided power. -/
noncomputable def infRatFuncSymplecticDivPow (m : ℕ) : ⨁ n : ℕ, HH k (InfRatFunc k) n :=
 (hochschildCohomology_infRatFunc k).symm (of (ExteriorSeriesTerm (InfRatFunc k) (ULift.{u} ℕ))
  (2 * m) (symplecticDivPowSeries (InfRatFunc k) m))
/-- Symplectic `w`. -/
noncomputable def infRatFuncSymplectic : ⨁ n : ℕ, HH k (InfRatFunc k) n :=
 (hochschildCohomology_infRatFunc k).symm (symplecticSeries (InfRatFunc k))
private noncomputable abbrev iE := hochschildCohomology_infRatFunc
private lemma i0 {x} (hx : iE k x 0 = 0) : x 0 = 0 :=
 (dG (iE k).toAddEquiv (fun n y => ⟨_, DFinsupp.ext fun m =>
  if h : m = n then by subst h; exact (of_eq_same ..).symm else
   (hochschildCohomology_genRatFunc_degree k _ n y m h).trans (of_eq_of_ne n m _ h).symm⟩) _).mp hx
private lemma sH {R H : Type u} [Field R] [Semiring H] [Algebra R H]
 (e : H ≃ₐ[R] CompletedExteriorSeries R (ULift.{u} ℕ)) : let x := e.symm (sS R)
 let y m := e.symm (of _ (2 * m) (symplecticDivPowSeries R m))
 e x 0 = 0 ∧ (∀ m, y m ≠ 0 ∧ x ^ m = m.factorial • y m) ∧ (∀ [CharZero R], ¬ IsNilpotent x) ∧
 (∀ p [Fact p.Prime] [CharP R p], x ^ (p - 1) ≠ 0) ∧
 (∀ N, ∃ f : Fin N -> H, (∀ j, e (f j) 0 = 0) ∧ (List.ofFn f).prod ≠ 0) := by
 intro x y; have s := e.apply_symm_apply (sS R)
 have d m := e.apply_symm_apply (of _ (2 * m) (symplecticDivPowSeries R m))
 have P {n} (h : x ^ n = 0) : sS R ^ n = 0 := by
  have q := congrArg e h; rwa [map_pow, map_zero, s] at q
 refine ⟨s.symm ▸ of_eq_of_ne 2 0 _ (by omega), fun m => ⟨fun h =>
   symplecticDivPowSeries_ne_zero R m (by
   have q := congrArg (· (2 * m)) ((d m).symm.trans (h.symm ▸ map_zero e))
   rwa [of_eq_same, DirectSum.zero_apply] at q),
  e.injective <| by rw [map_pow, map_nsmul, s, d, symplecticSeries_pow, <- of_smul,
   Nat.cast_smul_eq_nsmul R, map_nsmul]⟩, fun ⟨_, h⟩ => symplecticSeries_not_isNilpotent R ⟨_, P h⟩,
  fun p _ _ h => symplecticSeries_pow_pred_prime_ne_zero R p (P h), fun N => ?_⟩
 obtain ⟨g, z, q⟩ := extSeries_unbounded_products R N
 exact ⟨e.symm ∘ g, fun j => (e.apply_symm_apply _).symm ▸ z j, fun h => q (by
  simpa [map_list_prod, List.map_ofFn, comp_def] using congrArg e h)⟩
/-- `w` properties. -/
theorem infRatFuncSymplectic_properties :
 (infRatFuncSymplectic k 0 = 0) ∧ (∀ m : ℕ, infRatFuncSymplecticDivPow k m ≠ 0 ∧
  (infRatFuncSymplectic k) ^ m = m.factorial • infRatFuncSymplecticDivPow k m) ∧
 (ringChar k = 0 → ¬ IsNilpotent (infRatFuncSymplectic k)) ∧ (∀ (p : ℕ) [Fact p.Prime] [CharP k p],
  (infRatFuncSymplectic k) ^ (p - 1) ≠ 0 ∧ (infRatFuncSymplectic k) ^ p = 0) ∧
 (∀ N : ℕ, ∃ f : Fin N → ⨁ n : ℕ, HH k (InfRatFunc k) n,
  (∀ i, f i 0 = 0) ∧ (List.ofFn f).prod ≠ 0) := by
 let F := InfRatFunc k; have J := (algebraMap k F).injective
 obtain ⟨o, a, v, w, u⟩ := sH (iE k); have o' := i0 k o
 exact ⟨o', a, fun c => by have := c0 c; have := charZero_of_injective_algebraMap J; exact v,
  fun p _ _ => ⟨by have := cI J p; exact w p, pZ k F p (sK k) _ o'⟩,
  fun N => let ⟨f, z, q⟩ := u N; ⟨f, fun j => i0 k (z j), q⟩⟩
/-- Char-`0` iff. -/
theorem infRatFunc_nonNilpotent_iff :
 (∃ x : ⨁ n : ℕ, HH k (InfRatFunc k) n, x 0 = 0 ∧ ¬ IsNilpotent x) ↔ ringChar k = 0 := by
 have := Module.not_finite_of_infinite_basis (genRatFuncKaehlerBasis k (ULift.{u} ℕ))
 have := sK k; rw [nG]; tauto
end
end
end Mathoverflow490678

end
