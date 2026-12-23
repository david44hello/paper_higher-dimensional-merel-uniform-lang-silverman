# Cryptographic Timestamp Proof — paper_higher-dimensional-merel-uniform-lang-silverman (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_higher-dimensional-merel-uniform-lang-silverman (v3)`
- **Proof Package Generated:** `2026-12-23 05:26:59 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3cb8454bcfaf0272c7fa58174efd9d4c3071b360379089408984252434e58a86`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:26:57 UTC** (signed by DigiCert, serial `0x8C242D2B7D096BA5AA075C0028F0CA93`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:26 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf` | 933,257 | `933222a04e6951cccf3b85cd8441b2263056c978621fcafaed75a72f2f9537ae` |
| `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3.tex` | 157,835 | `37d92f2730a69e9826fae35698266d3566b82ec7f42110c9847d8c2f8f454234` |
| `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_source.zip` | 47,633 | `33a3da2da93d312f897683a5b1214f22f7e20bc1616d5a851adfa60a83f5035f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3cb8454bcfaf0272c7fa58174efd9d4c3071b360379089408984252434e58a86`) at **`2026-12-23 05:26:57 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf.tsr` certifies `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf` (SHA-256 `933222a04e6951cccf3b85cd8441b2263056c978621fcafaed75a72f2f9537ae`) at **`2026-12-23 05:26:57 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3cb8454bcfaf0272c7fa58174efd9d4c3071b360379089408984252434e58a86`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf.ots` certifies `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf` (SHA-256 `933222a04e6951cccf3b85cd8441b2263056c978621fcafaed75a72f2f9537ae`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25552932
- **GitHub:** https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25552932`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_higher-dimensional-merel-uniform-lang-silverman (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf` and `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
