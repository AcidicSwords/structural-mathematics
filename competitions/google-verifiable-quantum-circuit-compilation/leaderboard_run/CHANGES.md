# Changes to the public competition portfolio

Syed Asad Ali is the original circuit builder. The upstream NOTICE and the published circuit package's NOTICE.md identify the contributors to the component circuits.

The DQI circuit adds a seventh classical gauge anchor to Konradbhopenottaken's 900-qubit light-mu selector on Tony Li's decoder. The inverse component uses the repository's dead-guard cleanup of Goodpjw2008's 36-qubit public circuit.

Portfolio v2 uses The Loose Goose's chemistry factorization `0f045997` from version 4 of the qcc-light-mu-selector-dqi dataset and Goodpjw2008's version-43 ANGLE loaders. The repository's Clifford rewrite removes 116,990 CNOTs across the 15 updated loaders. Portfolio v1 used the repository's refit at the earlier published geometry.

Portfolio v3 refits the continuous FeMoCo weights within the version-4 angle grid. It combines those weights with the 15 Clifford-reduced loaders, the seven-anchor DQI decoder and the cleaned inverse-square-root circuit.

Portfolio v4 draws its inverse and FeMoCo components from Aaron Flouro's Apache-2.0 release of submission 59261581, dated 2 December 2026. The assembled archive includes his NOTICE.txt and the seven-anchor version of Tony Li's DQI component.

Portfolio v5 applies the repository's Clifford reduction to Aaron Flouro's 15 FeMoCo loaders and refits the continuous weights on the orbitals those circuits encode. The Givens tree, copy count and 69 discrete relations come from Aaron's release.

Portfolio v6 carries the same loader circuits and further optimizes the 405 native identity amplitudes in the chemistry factorization.
