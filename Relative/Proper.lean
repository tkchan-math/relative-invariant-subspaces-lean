import Relative.Factors
import Relative.Cylinder
import Relative.Sites

/-! ## From source and matrix coordinates to Theorem 3.1 -/
namespace Relative
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
variable {R : Type*} [NormedRing R] [StarRing R] [NormOneClass R] [NormedAlgebra ℂ R]
  {H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Compose on the algebra where the normal copy is defined. -/
def composeCopy {A : VonNeumannAlgebra K} {P : VonNeumannAlgebra H}
    {φ : (K →L[ℂ] K) → H →L[ℂ] H} (c : NormalCopy A P φ)
    (sc : ∀ z : ℂ, φ (algebraMap ℂ (K →L[ℂ] K) z) = algebraMap ℂ (H →L[ℂ] H) z)
    (π : R →⋆ₐ[ℂ] (K →L[ℂ] K)) (maps : ∀ x, π x ∈ A) :
    R →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun x := φ (π x)
  map_zero' := by rw [map_zero,c.zero]
  map_one' := by rw [map_one,c.one]
  map_mul' x y := by rw [map_mul,c.mul _ (maps _) _ (maps _)]
  map_add' x y := by
    rw [show x + y = x - (0 - y) by abel, map_sub, c.sub _ (maps _) _ (maps _),
      map_sub, map_zero, c.sub _ (zero_mem A) _ (maps _),c.zero]
    abel
  commutes' z := (congrArg φ (π.commutes z)).trans (sc z)
  map_star' x := by rw [map_star,c.adj _ (maps _)]

def ProperConclusion (M : VonNeumannAlgebra H) (a : R) (semi : Prop) : Prop :=
  ∃ ι : R →⋆ₐ[ℂ] (H →L[ℂ] H), Function.Injective ι ∧ (∀ x, ι x ∈ M) ∧
    RelativeWitness M (ι a) ∧ ∃ P : VonNeumannAlgebra H,
      (∀ N : VonNeumannAlgebra H, ι a ∈ N ↔ P ≤ N) ∧ ExpectedFactor M P ∧ (semi → TypeIIinf P)

/-- These identities make sense for *any* selected sites. The measured
source and tensor map here are the same for the two endpoint columns. -/
structure Amplification (M : VonNeumannAlgebra H) (B : VonNeumannAlgebra G)
    (a : R) (e : (G →L[ℂ] G) → G →L[ℂ] G) (j : ℕ → ℕ)
    (u : ℕ → G →L[ℂ] G) (semi : Prop) (K I : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] where
  t : ℕ → R
  first : ℕ → R
  last : ℕ → R
  L : ℕ → ℝ
  τ : ℕ → ℝ
  tower : SplitTower a t first last L τ
  A : VonNeumannAlgebra K
  π : R →⋆ₐ[ℂ] (K →L[ℂ] K)
  range : ∀ x, π x ∈ A
  inject : Function.Injective π
  contract : ∀ x, ‖π x‖ ≤ ‖x‖
  source : RelativeWitness A (π a)
  gen : ∀ N : VonNeumannAlgebra K, π a ∈ N → A ≤ N
  P : VonNeumannAlgebra H
  φ : (K →L[ℂ] K) → H →L[ℂ] H
  copy : NormalCopy A P φ
  sc : ∀ z : ℂ, φ (algebraMap ℂ (K →L[ℂ] K) z) = algebraMap ℂ (H →L[ℂ] H) z
  E : (H →L[ℂ] H) → H →L[ℂ] H
  exp : Expectation M P E
  factor : ScalarCenter P
  hf : Hyperfinite P
  typ : semi → TypeIIinf P
  U : ℕ → H →L[ℂ] H
  slices : Slices I M B E e U u
  unit : ∀ k, ‖U k‖ ≤ 1
  self : ∀ k, star (U k) = U k
  r : ℕ → H →L[ℂ] H
  hr : ∀ n, ‖r n‖ ≤ 1
  sa : ∀ n, adjoint (r n) = r n
  ref : Set H
  hd : Dense ref
  fixes : ∀ v ∈ ref, ∀ᶠ n in atTop, r n v = v
  columns : ∀ k, ∃ v w : H →L[ℂ] H,
    φ (π (first (j k))) + φ (π (first (j k))) = (v+w)*star (v+w) ∧
    φ (π (last (j k))) + φ (π (last (j k))) = (v-w)*star (v-w) ∧
    r (j k) = v*star v + w*star w ∧ U k*v = w ∧ U k*w = v

variable {M : VonNeumannAlgebra H} {B : VonNeumannAlgebra G}
  {a : R} {e : (G →L[ℂ] G) → G →L[ℂ] G} {j : ℕ → ℕ}
  {u : ℕ → G →L[ℂ] G} {semi : Prop} {I : Type*}

theorem amplify_selected (m : Amplification M B a e j u semi K I)
    (inc : StrictMono j) (self : ∀ k, star (u k) = u k)
    (base : ∀ x ∈ B, UltraLimit (fun k => u k*x*u k) (e x)) :
    ProperConclusion M a semi := by
  let ι := composeCopy m.copy m.sc m.π m.range
  have contract (x : R) : ‖ι x‖ ≤ ‖x‖ :=
    (m.copy.norm _ (m.range x)).le.trans (m.contract x)
  have weak (x) (hx : x ∈ B) :
      WeakLimit (fun k => u k*x*star (u k)) (e x) := by
    simp_rw [self]
    exact (base x hx).weak
  let D := fun n => ι (m.first n) + ι (m.last n)
  let F := fun n => ι (m.first n) - ι (m.last n)
  have flip (k) : F (j k) = m.r (j k) * m.U k := by
    obtain ⟨v,w,hp,hq,hr,x,y⟩ := m.columns k
    exact (signed_site _ _ v w _ _ hp hq hr (m.self k) x y).2.2.2
  obtain ⟨w,gen⟩ := reduce_to_flips m.tower m.copy m.source m.gen m.exp.toFaithfulBimodule
    m.slices m.unit weak ι.toAlgHom contract rfl j inc m.r D F m.hr m.sa m.ref m.hd m.fixes
    (fun n => by change ι (m.first n) + ι (m.first n) = _; unfold D F; abel)
    (fun n => by change ι (m.last n) + ι (m.last n) = _; unfold D F; abel) flip
  exact ⟨ι,fun x y h => m.inject (m.copy.inject _ (m.range x) _ (m.range y) h),
    fun x => m.exp.incl (m.copy.maps _ (m.range x)),w,m.P,gen,
    ⟨m.factor,m.hf,m.E,m.exp⟩,m.typ⟩

omit [NormOneClass R] in
theorem ProperConclusion.main (h : ProperConclusion M a semi) : MainConclusion M := by
  obtain ⟨ι,_,_,w,P,gen,f,_⟩ := h
  exact ⟨P,f,ι a,(gen P).mpr le_rfl,w⟩
end
end Relative
