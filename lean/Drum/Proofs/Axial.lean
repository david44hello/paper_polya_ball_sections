-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Drum.Proofs.AxialApply
public import Drum.Proofs.AxialAverage
public import Drum.Proofs.AxialMesh
public import Drum.Proofs.AxialSystem
public import Stacks.SharpPhase

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform
noncomputable section
namespace Drum
open Real Classical

/-- Lemma B3.1, through the sharp finite kinetic change. -/
theorem sharpCount_proof : Axial.SharpCount :=
  Axial.transfer (Axial.unit_trials Stacks.Kinetic.sharp_phase
    (Axial.fourier_sections Axial.spectral) Axial.mesh Axial.average)

end Drum
end
