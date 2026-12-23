# Cryptographic Timestamp Proof — paper_projective-lichnerowicz-obata (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_projective-lichnerowicz-obata (v3)`
- **Proof Package Generated:** `2026-12-23 04:14:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `abf3b692be4639ad7874d331e2e1c5daec8388c2eee1a408c8f0a09a7c3bae8f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:14:09 UTC** (signed by DigiCert, serial `0x6F1A2CF3E97CD46B942F5A95B9A0A5FE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:14 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf` | 870,658 | `b6dbdf6e44c93ebaf780fdbc8993b92c739384346f7d8ebe32afd249f87eafc7` |
| `Goel_projective_lichnerowicz_obata_every_signature_v3.tex` | 131,492 | `4c342df6416bc0987879686ec5329f6e048947f568fa5c210608a1b6e64c6947` |
| `Goel_projective_lichnerowicz_obata_every_signature_v3_source.zip` | 39,641 | `786522de2ab478f71e410e5b240891e4df8c5b710fa0dc8890865a57f31ecc3d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `abf3b692be4639ad7874d331e2e1c5daec8388c2eee1a408c8f0a09a7c3bae8f`) at **`2026-12-23 04:14:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf.tsr` certifies `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf` (SHA-256 `b6dbdf6e44c93ebaf780fdbc8993b92c739384346f7d8ebe32afd249f87eafc7`) at **`2026-12-23 04:14:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `abf3b692be4639ad7874d331e2e1c5daec8388c2eee1a408c8f0a09a7c3bae8f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf.ots` certifies `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf` (SHA-256 `b6dbdf6e44c93ebaf780fdbc8993b92c739384346f7d8ebe32afd249f87eafc7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550899
- **GitHub:** https://github.com/david44hello/paper_projective-lichnerowicz-obata/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550899`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_projective-lichnerowicz-obata/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_projective-lichnerowicz-obata`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf` and `Goel_projective_lichnerowicz_obata_every_signature_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
